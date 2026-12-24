'use strict';
const $=id=>document.getElementById(id),cv=$('c'),g=cv.getContext('2d');
const W=2000,H=1400,R=18,SPEED=240,GOAL=15,TIME=300,TAU=Math.PI*2;
const GUNS=[
 {n:'AS VAL',dmg:19,cd:.1,mag:30,rl:2,spd:1500,spread:.05,auto:1,len:34},
 {n:'Pompalı',dmg:13,cd:.8,mag:6,rl:2.4,spd:1200,spread:.17,pel:8,range:460,len:32},
 {n:'Keskin',dmg:90,cd:1.2,mag:5,rl:2.8,spd:2600,spread:.004,len:44},
 {n:'Tabanca',dmg:28,cd:.2,mag:12,rl:1.2,spd:1300,spread:.03,len:22},
 {n:'SMG',dmg:13,cd:.07,mag:40,rl:1.8,spd:1250,spread:.09,auto:1,len:26}];
// Her harita bir çeyrekten aynalanır; böylece iki taraf da eşit olur. [x,y,w,h]
const mirror=q=>{const m=new Map;for(const[x,y,w,h]of q)for(const a of[x,W-x-w])for(const b of[y,H-y-h])m.set([a,b,w,h].join(),[a,b,w,h]);return[...m.values()]};
const MAPS=[
 {n:'Depo',floor:'#2c363d',line:'#35424a',wall:'#7896a8',walls:mirror([[300,250,240,70],[300,320,70,150],[760,160,70,230],[880,640,240,120],[500,640,110,120]])},
 {n:'Çöl üssü',floor:'#8a7453',line:'#937d5b',wall:'#c9a873',walls:mirror([[240,200,110,110],[560,380,260,60],[760,440,60,120],[960,180,80,200],[200,670,260,60],[780,660,90,80]])},
 {n:'Kar şehri',floor:'#aebbc2',line:'#a1afb7',wall:'#566873',walls:mirror([[180,180,280,200],[640,180,200,200],[180,520,280,90],[660,530,120,130],[940,450,120,120]])},
 {n:'Gece limanı',floor:'#1d2436',line:'#27304a',wall:'#8a5fb0',walls:mirror([[200,160,90,300],[420,420,300,80],[860,240,90,200],[620,660,200,80]])}];
const COL=['#ffb238','#4fd1c5','#f56565','#90cdf4','#b794f4','#9ae66d','#f687b3','#f6e05e'];

let peer,hostConn,conns={},isHost=false,myId='h',code='',state='menu',mapI=0,gun=0;
let P={},bullets=[],parts=[],decals=[],feed=[],me=null,timeLeft=0,winner='',shake=0,ev=[],bid=0,sendT=0,mute=false,ac;
const PRE='catisma7q-oda-',SLOTS=10;
let meds=[],paused=false,hurt=0,mark=0,banner={t:0,s:''},corpses=[];
const spd=i=>i.sh?330:SPEED,medSpots=()=>[[1000,100],[1000,1300],[150,700],[1850,700],[1000,700]].filter(([x,y])=>!blocked(x,y,20));
const keys={},mouse={x:0,y:0,down:false};let clicks=0,reloads=0;

const clamp=(v,a,b)=>Math.max(a,Math.min(b,v));
const blocked=(x,y,r)=>x<r||y<r||x>W-r||y>H-r||MAPS[mapI].walls.some(([a,b,w,h])=>Math.hypot(x-clamp(x,a,a+w),y-clamp(y,b,b+h))<r);
function move(p,dx,dy){if(!blocked(p.x+dx,p.y,R))p.x+=dx;if(!blocked(p.x,p.y+dy,R))p.y+=dy}
function dir(k){const x=(k.d?1:0)-(k.a?1:0),y=(k.s?1:0)-(k.w?1:0),l=Math.hypot(x,y)||1;return[x/l,y/l]}
const input=()=>paused?{rc:reloads,c:clicks,ang:aim(),gun}:({sh:keys.ShiftLeft||keys.ShiftRight,w:keys.KeyW,a:keys.KeyA,s:keys.KeyS,d:keys.KeyD,fire:mouse.down,c:clicks,rc:reloads,ang:aim(),gun});
const cam=()=>{const z=Math.max(.6,Math.min(innerWidth/1300,innerHeight/800));return{z,x:me?me.x:W/2,y:me?me.y:H/2}};
function aim(){if(!me)return 0;return Math.atan2(mouse.y-innerHeight/2,mouse.x-innerWidth/2)}

/* ---- kurucu: oyunun tek doğrusu ---- */
function addPlayer(id,name,w,bot){
 const used=Object.values(P).map(p=>p.col);
 P[id]={id,name:String(name||'Oyuncu').slice(0,14),gun:GUNS[w]?w:0,want:GUNS[w]?w:0,bot,col:COL.find(c=>!used.includes(c))||COL[0],x:0,y:0,ang:0,hp:0,ammo:0,rl:0,cd:0,dead:.01,k:0,d:0,safe:0,in:{},c:null,rc:0,pend:false};
}
function spawn(p){
 let best,bd=-1;
 for(let i=0;i<60;i++){const x=60+Math.random()*(W-120),y=60+Math.random()*(H-120);if(blocked(x,y,R+10))continue;
  let d=1e9;for(const o of Object.values(P))if(o!==p&&o.dead<=0)d=Math.min(d,Math.hypot(o.x-x,o.y-y));
  if(d>bd){bd=d;best=[x,y]}}
 [p.x,p.y]=best||[40,40];p.gun=p.want;p.hp=100;p.ammo=GUNS[p.gun].mag;p.rl=p.cd=p.dead=0;p.safe=1.5;p.pend=false;
}
const sees=(a,b)=>{const n=Math.ceil(Math.hypot(b.x-a.x,b.y-a.y)/12);for(let i=1;i<n;i++)if(blocked(a.x+(b.x-a.x)*i/n,a.y+(b.y-a.y)*i/n,3))return false;return true};
function think(p,dt){
 let t,td=700;for(const o of Object.values(P))if(o!==p&&o.dead<=0){const d=Math.hypot(o.x-p.x,o.y-p.y);if(d<td&&sees(p,o)){t=o;td=d}}
 p.think=(p.think||0)-dt;
 if(p.think<=0){p.think=.4+Math.random()*.8;const a=Math.random()*TAU;p.in={w:Math.sin(a)<-.4,s:Math.sin(a)>.4,a:Math.cos(a)<-.4,d:Math.cos(a)>.4};p.err=(Math.random()-.5)*.3}
 if(t)p.ang=Math.atan2(t.y-p.y,t.x-p.x)+(p.err||0);else{const[x,y]=dir(p.in);if(x||y)p.ang=Math.atan2(y,x)}
 p.in.fire=!!t&&p.think<.7;p.pend=p.in.fire;
}
function sim(dt){
 timeLeft-=dt;
 for(const p of Object.values(P)){
  if(p.dead>0){p.dead-=dt;p.c=p.in.c;if(p.dead<=0)spawn(p);continue}
  if(p.bot)think(p,dt);
  const i=p.in,G=GUNS[p.gun],[x,y]=dir(i);
  move(p,x*spd(i)*dt,y*spd(i)*dt);
  p.calm=(p.calm||0)+dt;if(p.calm>5&&p.hp<100)p.hp=Math.min(100,p.hp+12*dt);
  medSpots().forEach(([mx,my],n)=>{if(!(meds[n]>0)&&p.hp<100&&Math.hypot(p.x-mx,p.y-my)<32){p.hp=Math.min(100,p.hp+50);meds[n]=15;ev.push(['h',p.id,mx,my])}});
  if(!p.bot){p.ang=+i.ang||0;if(i.c!==p.c){if(p.c!=null)p.pend=true;p.c=i.c}}
  p.cd-=dt;p.safe-=dt;
  const wantR=i.rc!==p.rc;p.rc=i.rc;
  if(p.rl>0){p.rl-=dt;if(p.rl<=0)p.ammo=G.mag}
  else if((wantR&&p.ammo<G.mag)||p.ammo<=0){p.rl=G.rl;ev.push(['r',p.id])}
  else if(p.cd<=0&&!i.sh&&(p.pend||(G.auto&&i.fire))){
   p.cd=G.cd;p.ammo--;p.pend=false;p.safe=0;
   for(let n=0;n<(G.pel||1);n++)ev.push(['s',++bid,p.id,p.x,p.y,p.ang+(Math.random()-.5)*2*G.spread,p.gun,n]);
  }
  if(p.cd>.15)p.pend=false;
 }
 ev.filter(e=>e[0]==='s'&&!e.done).forEach(e=>{e.done=1;addBullet(e)});
 meds=meds.map(t=>t-dt);
 flyBullets(dt,true);
 const top=Object.values(P).sort((a,b)=>b.k-a.k)[0];
 if(top&&(top.k>=GOAL||timeLeft<=0)){winner=top.name;state='over';broadcast();toLobbyUI()}
}
function addBullet([,id,owner,x,y,a,w,n]){
 const G=GUNS[w],mx=x+Math.cos(a)*(R+G.len-8),my=y+Math.sin(a)*(R+G.len-8);
 bullets.push({id,owner,x,y,a,w,far:0});
 if(!n){parts.push({t:'flash',x:mx,y:my,a,life:.06,max:.06});
  parts.push({t:'shell',x,y,vx:Math.cos(a+1.7)*150,vy:Math.sin(a+1.7)*150,life:1,max:1});
  const d=me?Math.hypot(x-me.x,y-me.y):0;sound(w,Math.max(0,1-d/1200));if(owner===myId)shake=w===0?3:9}
}
function flyBullets(dt,auth){
 bullets=bullets.filter(b=>{
  const G=GUNS[b.w];let left=G.spd*dt;
  while(left>0){const s=Math.min(6,left);left-=s;b.x+=Math.cos(b.a)*s;b.y+=Math.sin(b.a)*s;b.far+=s;
   if(b.far>(G.range||2400))return false;
   if(blocked(b.x,b.y,2)){if(auth)ev.push(['x',b.id,b.x,b.y,0]);return false}
   if(auth)for(const p of Object.values(P))if(p.id!==b.owner&&p.dead<=0&&Math.hypot(p.x-b.x,p.y-b.y)<R){
    const hit=p.safe<=0;ev.push(['x',b.id,b.x,b.y,hit?1:0,hit?G.dmg:0,b.owner,p.id]);if(hit){p.hp-=G.dmg;p.calm=0;if(p.hp<=0)kill(p,P[b.owner],b.a)}return false}
  }return true});
}
function kill(p,by,a){p.hp=0;p.dead=3;p.d++;p.streak=0;if(by){by.k++;by.streak=(by.streak||0)+1}ev.push(['k',by?.name||'?',p.name,p.x,p.y,a,p.col,by?.id,p.id,by?.streak||0])}

/* ---- ağ ---- */
const snap=()=>({t:'s',state,mapI,timeLeft,winner,meds,P:Object.values(P).map(({in:_,...p})=>p)});
function broadcast(){const m=snap();m.ev=ev;for(const c of Object.values(conns))if(c.open)c.send(m);ev.forEach(effect);ev=[]}
const burst=(x,y,n,v,col,life,a)=>{for(let i=0;i<n;i++){const d=a==null?Math.random()*TAU:a+(Math.random()-.5)*1.4,q=v*(.2+Math.random());parts.push({t:'dot',x,y,vx:Math.cos(d)*q,vy:Math.sin(d)*q,life,max:life,col})}};
const stain=(x,y,r)=>{decals.push([x,y,r]);if(decals.length>250)decals.shift()};
function effect(e){
 if(e[0]==='x'){const[,id,x,y,blood,dmg,owner,victim]=e;bullets=bullets.filter(b=>b.id!==id);
  burst(x,y,blood?10:6,200,blood?'#d8323c':'#ffd28a',.35);
  if(blood){stain(x,y,4+Math.random()*6);parts.push({t:'num',x,y:y-24,vy:-60,vx:.1,life:.7,max:.7,s:dmg});
   if(owner===myId){mark=.18;sound(4,.5)}if(victim===myId){hurt=.5;shake=10}}}
 if(e[0]==='k'){const[,by,name,x,y,a,col,byId,id,streak]=e;
  feed.push({s:`${by} ➜ ${name}`,t:4});if(feed.length>5)feed.shift();
  burst(x,y,40,380,'#c0222e',.6,a);burst(x,y,14,200,col,.9);
  parts.push({t:'ring',x,y,life:.45,max:.45,col});
  for(let i=0;i<14;i++){const d=Math.random()*50;stain(x+Math.cos(a)*d+(Math.random()-.5)*30,y+Math.sin(a)*d+(Math.random()-.5)*30,5+Math.random()*13)}
  corpses.push({x,y,a,col,t:8});sound(2,me?Math.max(0,1-Math.hypot(x-me.x,y-me.y)/1200):.5);
  if(byId===myId){banner={t:1.8,s:streak>4?'Durdurulamıyorsun':streak>2?streak+' seri!':streak===2?'Çifte vuruş':name+' indirildi'}}
  if(id===myId)shake=18}
 if(e[0]==='h'){burst(e[2],e[3],14,120,'#6ee787',.6);if(e[1]===myId)sound(4,1)}
 if(e[0]==='r'&&e[1]===myId)sound(4,.6);
}
function apply(m){
 const was=state;state=m.state;mapI=m.mapI;timeLeft=m.timeLeft;winner=m.winner;meds=m.meds||[];
 const next={};
 for(const s of m.P){const o=P[s.id];next[s.id]=s;s.tx=s.x;s.ty=s.y;
  if(o&&o.dead<=0&&s.dead<=0&&Math.hypot(o.x-s.x,o.y-s.y)<150){s.x=o.x;s.y=o.y}}
 P=next;me=P[myId]||null;
 for(const e of m.ev){if(e[0]==='s')addBullet(e);else effect(e)}
 if(state==='play'){if(was!=='play'){bullets=[];parts=[];decals=[];feed=[];corpses=[]}$('menu').hidden=true}else toLobbyUI();
}
const say=s=>$('msg').textContent=s;
function lost(t){state='dead';say(t);$('menu').hidden=false;$('lobby').hidden=true;$('join').hidden=false;if(peer)peer.destroy();peer=hostConn=null;P={};me=null;conns={}}
function open(host,slot){
 if(!window.Peer)return say('Bağlantı kütüphanesi yüklenemedi. Sayfayı yenile.');
 if(peer)return;
 isHost=host;code=host?(slot||1):slot;localStorage.setItem('name',$('name').value);say('Bağlanıyor…');
 peer=new Peer(host?PRE+code:undefined);
 peer.on('error',e=>{
  if(host&&e.type==='unavailable-id'&&!P.h){peer.destroy();peer=null;return code<SLOTS?open(true,code+1):say('Tüm odalar dolu. Odalar listesinden birine katıl.')}
  if(hostConn?.open||(host&&P.h))return say('Eşleştirme sunucusuyla bağlantı sorunu. Oda açık.');
  lost(e.type==='peer-unavailable'?'Bu oda kapanmış. Listeyi yenile.':'Bağlantı hatası ('+e.type+'). Tekrar dene.')});
 peer.on('disconnected',()=>{if(peer&&!peer.destroyed)peer.reconnect()});
 peer.on('open',()=>{
  if(host){if(P.h)return;myId='h';addPlayer('h',$('name').value,gun);me=P.h;state='lobby';say('');toLobbyUI();return}
  if(hostConn)return;
  myId=peer.id;const h=hostConn=peer.connect(PRE+code,{reliable:true,serialization:'json'});
  setTimeout(()=>{if(hostConn===h&&!h.open)lost('Kurucuya ulaşılamadı. Ağın bağlantıyı engelliyor olabilir.')},12000);
  h.on('open',()=>{say('');h.send({t:'hi',name:$('name').value,gun})});
  h.on('data',m=>{if(m.t==='s')apply(m);if(m.t==='full')lost('Oda dolu.')});
  h.on('close',()=>{if(state!=='dead')lost('Kurucu ayrıldı, oda kapandı.')});
 });
 if(host)peer.on('connection',c=>{
  c.on('data',m=>{const p=P[c.peer],humans=Object.values(P).filter(x=>!x.bot);
   if(m.t==='info'&&P.h)c.send({t:'info',slot:code,host:P.h.name,map:MAPS[mapI].n,state,n:humans.length,bots:Object.keys(P).length-humans.length,time:timeLeft,top:Math.max(0,...Object.values(P).map(x=>x.k))});
   if(m.t==='hi'&&!p){if(humans.length>=8){c.send({t:'full'});return}conns[c.peer]=c;addPlayer(c.peer,m.name,m.gun);broadcast();toLobbyUI()}
   if(m.t==='in'&&p){p.in=m.i;if(GUNS[m.i.gun])p.want=m.i.gun}});
  c.on('close',()=>{delete P[c.peer];delete conns[c.peer];toLobbyUI()});
 });
}
let scanner;
function scan(){
 if(!window.Peer)return say('Bağlantı kütüphanesi yüklenemedi. Sayfayı yenile.');
 scanner?.destroy();const box=$('roomlist'),s=scanner=new Peer();let found=0;box.textContent='Odalar aranıyor…';
 s.on('error',e=>{if(e.type!=='peer-unavailable'&&s===scanner)box.textContent='Liste alınamadı. Yenile’ye bas.'});
 s.on('open',()=>{for(let n=1;n<=SLOTS;n++){const c=s.connect(PRE+n,{reliable:true,serialization:'json'});
  c.on('open',()=>c.send({t:'info'}));
  c.on('data',m=>{if(m.t!=='info'||s!==scanner)return;if(!found++)box.textContent='';
   const row=document.createElement('div'),info=document.createElement('span'),b=document.createElement('button');row.className='room';
   const st={lobby:'Lobide',play:`Oynanıyor · ${Math.ceil(m.time/60)} dk kaldı · en yüksek ${m.top}`,over:'Maç bitti'}[m.state]||'';
   info.textContent=`Oda ${m.slot} — ${m.host} · ${m.map}\n${m.n}/8 oyuncu${m.bots?' + '+m.bots+' bot':''} · ${st}`;
   b.textContent=m.n>=8?'Dolu':'Katıl';b.disabled=m.n>=8;b.onclick=()=>{s.destroy();open(false,m.slot)};row.append(info,b);box.append(row)})}
  setTimeout(()=>{if(s===scanner&&!found)box.textContent='Şu an açık oda yok. İlk odayı sen kur.';s.destroy()},7000)});
}
function start(){
 for(const id in P)if(P[id].bot)delete P[id];
 if($('bots').checked)['Kurt','Şahin','Ayı'].forEach((n,i)=>addPlayer('b'+i,'Bot '+n,i,true));
 bullets=[];parts=[];decals=[];feed=[];ev=[];
 for(const p of Object.values(P)){p.k=p.d=0;p.dead=.01;p.rc=p.in.rc;p.c=p.in.c??null}
 state='play';timeLeft=TIME;meds=[];corpses=[];for(const p of Object.values(P))p.streak=p.calm=0;for(const p of Object.values(P))spawn(p);$('menu').hidden=true;
}

/* ---- arayüz ---- */
function toLobbyUI(){
 if(state==='play')return;
 $('menu').hidden=false;$('join').hidden=true;$('lobby').hidden=false;$('room').textContent=code;
 $('host').hidden=!isHost;$('wait').hidden=isHost;
 $('start').textContent=state==='over'?'Yeni maç başlat':'Maçı başlat';
 const l=$('list');l.textContent='';
 const add=s=>{const li=document.createElement('li');li.textContent=s;l.append(li)};
 if(state==='over')add('Kazanan: '+winner);
 Object.values(P).sort((a,b)=>b.k-a.k).forEach(p=>add(`${p.name} · ${GUNS[p.want].n}`+(state==='over'?` · ${p.k} leş / ${p.d} ölüm`:'')));
}
function choices(el,names,get,set){names.forEach((n,i)=>{const b=document.createElement('button');b.textContent=n;b.onclick=()=>{set(i);[...el.children].forEach((c,j)=>c.className=j===get()?'on':'')};b.className=i===get()?'on':'';el.append(b)})}
function pick(i){gun=i;[...$('guns').children].forEach((c,j)=>c.className=j===i?'on':'');if(isHost&&P.h){P.h.want=i;toLobbyUI()}}
choices($('guns'),GUNS.map(x=>x.n),()=>gun,pick);
choices($('maps'),MAPS.map(x=>x.n),()=>mapI,i=>mapI=i);
$('create').onclick=()=>open(true);
$('rooms').onclick=()=>{$('browser').hidden=false;scan()};$('refresh').onclick=scan;
const invite=+new URLSearchParams(location.search).get('oda');
if(invite>=1&&invite<=SLOTS){$('invite').hidden=false;$('invite').textContent=`Davet edildiğin odaya katıl (Oda ${invite})`;$('invite').onclick=()=>open(false,invite)}
const home=()=>{peer?.destroy();location.href=location.pathname};
$('home').onclick=$('quit').onclick=home;
const pause=v=>{paused=v;release();$('pause').hidden=!v};
$('menubtn').onclick=()=>pause(true);$('resume').onclick=()=>pause(false);$('start').onclick=()=>{document.activeElement.blur();start()};
$('copy').onclick=()=>{const u=location.origin+location.pathname+'?oda='+code;navigator.clipboard.writeText(u).then(()=>say('Link kopyalandı.'),()=>say(u))};
$('name').value=localStorage.getItem('name')||'Oyuncu'+(Math.random()*90+10|0);

addEventListener('keydown',e=>{if(e.target.tagName==='INPUT')return;if(e.code==='Escape'&&state==='play'){pause(!paused);return}keys[e.code]=true;if(e.repeat)return;
 if(e.code==='KeyR')reloads++;if(e.code==='KeyM')mute=!mute;const n=+e.key-1;if(GUNS[n])pick(n)});
addEventListener('keyup',e=>keys[e.code]=false);
const release=()=>{for(const k in keys)keys[k]=false;mouse.down=false};
addEventListener('blur',release);addEventListener('mouseup',()=>mouse.down=false);
addEventListener('mousemove',e=>{mouse.x=e.clientX;mouse.y=e.clientY});
cv.addEventListener('mousedown',e=>{if(e.button===0){mouse.down=true;clicks++}});
addEventListener('contextmenu',e=>e.preventDefault());

function sound(w,vol){
 if(mute||vol<=0)return;try{ac=ac||new AudioContext();const d=[.09,.25,.35,.1,.05][w],n=ac.sampleRate*d|0,b=ac.createBuffer(1,n,ac.sampleRate),a=b.getChannelData(0);
 for(let i=0;i<n;i++)a[i]=(Math.random()*2-1)*(1-i/n)**3;
 const s=ac.createBufferSource(),f=ac.createBiquadFilter(),v=ac.createGain();s.buffer=b;f.type='lowpass';f.frequency.value=[2400,1100,1600,3200,900][w];v.gain.value=.25*vol;s.connect(f).connect(v).connect(ac.destination);s.start()}catch{}
}

/* ---- döngü ---- */
let last=performance.now();
function tick(){
 const now=performance.now(),dt=Math.min(.05,(now-last)/1000);last=now;
 if(state==='play'){
  if(isHost){P.h.in=input();sim(dt)}
  else{for(const p of Object.values(P)){if(p.dead>0)continue;
    if(p.id===myId){const[x,y]=dir(input());const k=input();move(p,x*spd(k)*dt,y*spd(k)*dt);p.ang=aim();p.x+=(p.tx-p.x)*.04;p.y+=(p.ty-p.y)*.04}
    else{p.x+=(p.tx-p.x)*.3;p.y+=(p.ty-p.y)*.3}}
   flyBullets(dt,false)}
  parts=parts.filter(q=>{q.life-=dt;if(q.vx){q.x+=q.vx*dt;q.y+=q.vy*dt;q.vx*=.9;q.vy*=.9}return q.life>0});
  corpses=corpses.filter(c=>(c.t-=dt)>0);hurt-=dt;mark-=dt;banner.t-=dt;
  feed=feed.filter(f=>(f.t-=dt)>0);shake*=.85;
 }
 if(isHost&&P.h&&state!=='play'&&now-sendT>500){sendT=now;broadcast();toLobbyUI()}
 $('menubtn').hidden=state!=='play';if(state!=='play'&&paused){paused=false;$('pause').hidden=true}
 if(now-sendT>33){sendT=now;if(isHost&&state==='play')broadcast();else if(hostConn&&hostConn.open)hostConn.send({t:'in',i:input()})}
}
// Worker zamanlayıcısı, kurucu sekme değiştirince oyunun durmasını önler.
new Worker(URL.createObjectURL(new Blob(['setInterval(()=>postMessage(0),16)']))).onmessage=tick;

/* ---- çizim ---- */
const box=(x,y,w,h,c,r=5)=>{g.fillStyle=c;g.beginPath();g.roundRect(x,y,w,h,r);g.fill()};
const dot=(x,y,r,c)=>{g.fillStyle=c;g.beginPath();g.arc(x,y,r,0,TAU);g.fill()};
const text=(s,x,y,size=14,c='#fff',al='center')=>{g.font=`700 ${size}px system-ui`;g.textAlign=al;g.lineWidth=3;g.strokeStyle='#0009';g.strokeText(s,x,y);g.fillStyle=c;g.fillText(s,x,y)};
function soldier(p){
 const G=GUNS[p.gun],moving=Math.hypot(p.x-(p.px??p.x),p.y-(p.py??p.y))>.5;p.px=p.x;p.py=p.y;
 const s=moving?Math.sin(performance.now()/80)*8:0;
 dot(p.x+8,p.y+11,R,'#0005');
 g.save();g.translate(p.x,p.y);g.rotate(p.ang);g.globalAlpha=p.safe>0?.55:1;
 box(-8+s,-15,20,10,'#20262b');box(-8-s,5,20,10,'#20262b');
 box(-13,-18,23,36,'#d5dbde',11);box(-15,-12,19,24,'#3d474f');box(-21,-9,9,18,'#59656e');
 box(0,8,20,8,'#c3cbd0',4);box(10,-10,18,7,'#c3cbd0',4);
 box(8,1,G.len,6,'#101316',2);box(16,6,6,9,'#101316',2);if(p.gun===2)box(20,-1,16,4,'#333d45',2);
 dot(19,7,4,'#262c31');dot(27,0,4,'#262c31');
 dot(1,0,11,'#f1f4f5');g.strokeStyle=p.col;g.lineWidth=4;g.beginPath();g.arc(1,0,7,2,4.3);g.stroke();
 g.restore();
}
function draw(){
 requestAnimationFrame(draw);
 const d=devicePixelRatio||1,w=innerWidth,h=innerHeight;
 if(cv.width!==(w*d|0)||cv.height!==(h*d|0)){cv.width=w*d;cv.height=h*d}
 g.setTransform(d,0,0,d,0,0);g.fillStyle='#171d22';g.fillRect(0,0,w,h);
 const M=MAPS[mapI],c=cam();
 g.save();g.translate(w/2+(Math.random()-.5)*shake,h/2+(Math.random()-.5)*shake);g.scale(c.z,c.z);g.translate(-c.x,-c.y);
 g.fillStyle=M.floor;g.fillRect(0,0,W,H);g.strokeStyle=M.line;g.lineWidth=2;g.beginPath();
 for(let x=0;x<=W;x+=100){g.moveTo(x,0);g.lineTo(x,H)}for(let y=0;y<=H;y+=100){g.moveTo(0,y);g.lineTo(W,y)}g.stroke();
 g.strokeStyle=M.wall;g.lineWidth=12;g.strokeRect(-6,-6,W+12,H+12);
 for(const[x,y,r]of decals)dot(x,y,r,'#7a101866');
 for(const q of parts)if(q.t==='shell')box(q.x,q.y,5,2,'#d9ad55',1);
 for(const k of corpses){g.save();g.globalAlpha=Math.min(1,k.t/2);g.translate(k.x,k.y);g.rotate(k.a);box(-22,-13,34,26,'#8d979c',10);box(-36,-12,18,8,'#20262b');box(-34,6,18,8,'#20262b');box(2,-27,8,20,'#aab3b8',4);box(-6,9,8,20,'#aab3b8',4);dot(17,0,10,'#cfd5d8');dot(19,0,4,k.col);g.restore()}
 const T=performance.now()/300;
 medSpots().forEach(([x,y],n)=>{if(meds[n]>0)return;const r=Math.sin(T+n)*2;dot(x,y,24+r,'#6ee78733');box(x-13,y-13,26,26,'#eef5f0');box(x-3,y-9,6,18,'#2fa45a',1);box(x-9,y-3,18,6,'#2fa45a',1)});
 for(const p of Object.values(P))if(p.dead<=0)soldier(p);
 g.lineCap='round';
 for(const b of bullets){const l=Math.min(b.far-30,70);if(l<=0)continue;g.strokeStyle='#ffc34d';g.lineWidth=b.w===2?4:2.5;g.beginPath();g.moveTo(b.x,b.y);g.lineTo(b.x-Math.cos(b.a)*l,b.y-Math.sin(b.a)*l);g.stroke()}
 for(const q of parts){
  if(q.t==='num')text(q.s,q.x,q.y,16,'#ffd28a');
  if(q.t==='ring'){g.globalAlpha=q.life/q.max;g.strokeStyle=q.col;g.lineWidth=5;g.beginPath();g.arc(q.x,q.y,20+(1-q.life/q.max)*70,0,TAU);g.stroke();g.globalAlpha=1}
  if(q.t==='dot')dot(q.x,q.y,3*q.life/q.max,q.col);
  if(q.t==='flash'){g.globalCompositeOperation='lighter';dot(q.x,q.y,30,'#ff9b2030');dot(q.x,q.y,13,'#ffb23899');dot(q.x+Math.cos(q.a)*5,q.y+Math.sin(q.a)*5,6,'#fff3c4');g.globalCompositeOperation='source-over'}}
 for(const[x,y,a,b]of M.walls){box(x+14,y+18,a,b,'#0004',8);box(x,y,a,b,M.wall,8);box(x+7,y+7,a-14,b-14,'#ffffff1c');box(x+7,y+b-12,a-14,5,'#0003',2)}
 for(const p of Object.values(P))if(p.dead<=0){text(p.name,p.x,p.y-38,13,p.col);box(p.x-22,p.y-32,44,5,'#0008',2);box(p.x-22,p.y-32,44*p.hp/100,5,p.hp>35?'#6ee787':'#ff6b6b',2)}
 g.restore();
 const v=g.createRadialGradient(w/2,h/2,h*.3,w/2,h/2,Math.max(w,h)*.7);v.addColorStop(0,'#0000');v.addColorStop(1,'#0009');g.fillStyle=v;g.fillRect(0,0,w,h);
 if(state!=='play'||!me)return;
 const G=GUNS[me.gun],t=Math.max(0,Math.ceil(timeLeft));
 text(`${t/60|0}:${String(t%60).padStart(2,'0')}  ·  hedef ${GOAL}`,w/2,30,18);
 text(`${G.n}  ${me.rl>0?'dolduruluyor…':me.ammo+' / '+G.mag}`,w-20,h-24,24,'#ffb238','right');
 box(20,h-38,200,14,'#0008');box(20,h-38,2*me.hp,14,me.hp>35?'#6ee787':'#ff6b6b');
 Object.values(P).sort((a,b)=>b.k-a.k).slice(0,6).forEach((p,i)=>text(`${p.name}  ${p.k}`,18,28+i*20,14,p.col,'left'));
 feed.forEach((f,i)=>text(f.s,w-18,28+i*20,14,'#fff','right'));
 if(me.dead>0)text(`Vuruldun. ${Math.ceil(me.dead)} saniye içinde doğacaksın`,w/2,h/2,24);
 if(hurt>0||me.hp<30&&me.dead<=0){g.fillStyle=`rgba(210,20,40,${Math.max(hurt*.5,me.hp<30?.12:0)})`;g.fillRect(0,0,w,h)}
 if(banner.t>0)text(banner.s,w/2,h*.22,30,'#ffb238');
 const mw=180,k=mw/W,mx=w-mw-18,my=h-H*k-62;box(mx,my,mw,H*k,'#000a');
 for(const[a,b,cw,ch]of M.walls)box(mx+a*k,my+b*k,cw*k,ch*k,M.wall,1);dot(mx+me.x*k,my+me.y*k,4,'#fff');
 const{x,y}=mouse;if(mark>0){g.strokeStyle='#ff5a5a';g.lineWidth=3;g.beginPath();for(const a of[-1,1])for(const b of[-1,1]){g.moveTo(x+a*7,y+b*7);g.lineTo(x+a*16,y+b*16)}g.stroke()}g.strokeStyle='#fff';g.lineWidth=2;g.beginPath();g.arc(x,y,9,0,TAU);for(const[a,b]of[[1,0],[-1,0],[0,1],[0,-1]]){g.moveTo(x+a*6,y+b*6);g.lineTo(x+a*15,y+b*15)}g.stroke();
}
draw();
