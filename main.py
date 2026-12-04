import os,json,urllib.request as U
E=os.environ["MAKEFUN_ENV_URL"]
def P(p,b):
 return json.load(U.urlopen(U.Request(E+p,json.dumps(b).encode(),{"content-type":"application/json"})))
S=[-1]*128;J=[-1]*128;MM=[0]*32;KK=[0]*32
for q in range(32):
 r=q>>2;f=2*(q&3)+(r&1)
 a=[0,0,2,4,7,11,16,0][r]
 if 2<=r<=5 and 2<=f<=5:a+=3
 if f in(0,7):a-=1
 if r==0:a+=8 if f in(2,6) else 4 if f==4 else 0
 MM[q]=a
 c=min(f,7-f)+min(r,7-r);KK[q]=3*c-6
 for d,(x,y) in enumerate(((1,-1),(1,1),(-1,-1),(-1,1))):
  r1=r+x;f1=f+y
  if 0<=r1<8 and 0<=f1<8:S[q*4+d]=r1*4+(f1>>1)
  r2=r1+x;f2=f1+y
  if 0<=r2<8 and 0<=f2<8:J[q*4+d]=r2*4+(f2>>1)
def md(a,b):
 r=((a>>2)+(b>>2))>>1;f=(2*(a&3)+(a>>2&1)+2*(b&3)+(b>>2&1))>>1
 return r*4+(f>>1)
CB=0xF0000000;CW=15;MT=99999;MAN=100;KG=160
def gen(us,th,k,s):
 oc=us|th;cr=CB if s==0 else CW;mf=0 if s==0 else 2;out=[]
 def j(sq,fr,fi,la,oc,tt,tk,kg):
  any=0;b=sq*4
  for d in range(fi,la+1):
   ln=J[b+d]
   if ln<0 or oc>>ln&1:continue
   mi=S[b+d]
   if not tt>>mi&1:continue
   any=1;t=tk|1<<mi
   if kg or not cr>>ln&1:j(ln,fr,fi,la,oc&~(1<<mi),tt&~(1<<mi),t,kg)
   else:out.append(fr|ln<<5|t<<10)
  if not any and tk:out.append(fr|sq<<5|tk<<10)
 x=us
 while x:
  b=x&-x;q=b.bit_length()-1;x^=b
  kg=k>>q&1;j(q,q,0 if kg else mf,3 if kg else mf+1,oc&~b,th,0,kg)
 if out:return list(set(out))
 x=us
 while x:
  b=x&-x;q=b.bit_length()-1;x^=b
  kg=k>>q&1
  for d in range(0 if kg else mf,4 if kg else mf+2):
   t=S[q*4+d]
   if t>=0 and not oc>>t&1:out.append(q|t<<5)
 return out
def mk(us,th,k,s,m,qt):
 fr=m&31;to=m>>5&31;t=m>>10
 u=us&~(1<<fr)|1<<to;o=th&~t
 kg=k&~t
 if k>>fr&1:kg^=1<<fr|1<<to
 elif s==0 and to>27 or s==1 and to<4:kg|=1<<to
 return o,u,kg,1-s,0 if t else qt+1
def ev(us,th,k,s):
 mat=0;po=0;x=us;bm=s==0
 while x:
  b=x&-x;q=b.bit_length()-1;x^=b
  if k>>q&1:mat+=KG;po+=KK[q if bm else 31-q]
  else:mat+=MAN;po+=MM[q if bm else 31-q]
 x=th
 while x:
  b=x&-x;q=b.bit_length()-1;x^=b
  if k>>q&1:mat-=KG;po-=KK[31-q if bm else q]
  else:mat-=MAN;po-=MM[31-q if bm else q]
 z=mat+po+int(mat*(24-(us|th).bit_count())/96)
 return z
class X(Exception):pass
N=0;LM=0;H=[0]*2048;KL=[-1]*2048;TT={}
def ne(us,th,k,s,q,d,a,b,pl):
 global N
 N+=1
 if N>LM:raise X
 if q>39:return 0
 mv=gen(us,th,k,s)
 if not mv:return -MT+pl
 ca=mv[0]>>10!=0
 if d<1 and not ca:return ev(us,th,k,s)
 ky=us|th<<32|k<<64|s<<96|q<<97|pl<<103
 e=TT.get(ky);tm=-1
 if e:
  v=e[2]
  if e[0]>=d and (e[1]==0 or e[1]==1 and v>=b or e[1]==2 and v<=a):return v
  tm=e[3]
 def ok(m):
  if m==tm:return 1<<50
  t=m>>10
  if t:return (1<<40)+t.bit_count()*16+(k&t).bit_count()
  if m==KL[pl*2]:return 1<<39
  if m==KL[pl*2+1]:return 1<<38
  return H[(s<<10)+((m&31)<<5)+(m>>5&31)]
 mv.sort(key=ok,reverse=True)
 a0=a;be=-MT-1;bm=mv[0]
 for m in mv:
  u,t2,kk,ss,qq=mk(us,th,k,s,m,q)
  v=-ne(u,t2,kk,ss,qq,d-1,-b,-a,pl+1)
  if v>be:be=v;bm=m
  if v>a:a=v
  if a>=b:
   if not m>>10:
    KL[pl*2+1]=KL[pl*2];KL[pl*2]=m
    H[(s<<10)+((m&31)<<5)+(m>>5&31)]+=d*d+1
   break
 TT[ky]=(d,0 if be<=a0 else 1 if be>=b else 2,be,bm)
 return be
def find(g,rm,us,th,k,s,q):
 global N,LM,H,KL,TT
 if len(rm)==1:return rm[0]
 TT={};H=[0]*2048;KL=[-1]*2048
 od=rm[:];bm=rm[0];N=0
 for d in range(1,64):
  LM=8000
  try:
   a=-MT-1;sc=[]
   for m in od:
    u,t2,kk,ss,qq=mk(us,th,k,s,m,q)
    v=-ne(u,t2,kk,ss,qq,d-1,-MT-1,-a,1)
    sc.append((v,m))
    if v>a:a=v
   sc.sort(key=lambda z:-z[0]);od=[m for v,m in sc];bm=od[0]
   if a>MT-900:break
  except X:break
 return bm
while 1:
 g=P("/game",{})
 if g["status"]=="done":break
 while g["status"]=="your_move":
  po=g["position"].split();b=po[0];s=0 if po[1]=="b" else 1;q=int(po[2]);us=th=k=0
  for i,c in enumerate(b):
   z=1<<i
   if c in"bB":us|=z
   elif c in"wW":th|=z
   if c in"BW":k|=z
  if s:us,th=th,us
  mp={}
  for t in g["legal_moves"]:
   x=[(ord(t[i+1])-49)*4+((ord(t[i])-97)>>1) for i in range(0,len(t),2)]
   c=0
   for i in range(len(x)-1):
    if abs((x[i]>>2)-(x[i+1]>>2))==2:c|=1<<md(x[i],x[i+1])
   mp[x[0]|x[-1]<<5|c<<10]=t
  g=P("/move",{"game":g["game"],"move":mp[find(g,list(mp),us,th,k,s,q)]})
