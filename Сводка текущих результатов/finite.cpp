// g++ -O3 -std=c++17 finite.cpp -o finite
// F2, d <= 16. Input d, then the d*d entries of the bracket as bit masks.
#include <bits/stdc++.h>
using namespace std;
using V=vector<int>;
using M=vector<V>;
int d,q;
M A,F;
V sig;
vector<V> classes;
int mv(const V& B,int x){
 int y=0;for(;x;x&=x-1)y^=B[__builtin_ctz(x)];return y;
}
int br(int x,int y){return mv(A[x],y);}
int reduce(int x,const V& B){for(int y:B)x=min(x,x^y);return x;}
bool adjoin(V& B,int x){
 x=reduce(x,B); if(!x)return false;
 for(int& y:B)y=min(y,y^x);
 B.insert(lower_bound(B.begin(),B.end(),x,greater<int>()),x);return true;
}
V canon(V W){V B;for(int x:W)adjoin(B,x);return B;}
V ker(const V& B){
 int p[16]={},co[16]={};V K;
 for(int i=0;i<int(B.size());i++){
  int x=B[i],m=1<<i;
  while(x){
   int j=31-__builtin_clz(x);
   if(!p[j]){p[j]=x;co[j]=m;break;}
   x^=p[j];m^=co[j];
  }
  if(!x)K.push_back(m);
 }
 return K;
}
V span(const V& B){
 V R(1); for(int b:B){int n=R.size();for(int i=0;i<n;++i)R.push_back(b^R[i]);}return R;
}
bool nil(const V& H){
 V B=H;
 while(!B.empty()){
  V C;
  for(int x:H)for(int y:B)adjoin(C,br(x,y));
  if(C.size()>=B.size())return false;
  B=move(C);
 }return true;
}
bool selfnorm(const V& H){
 V N;
 for(int x:H){
  V cols(d);
  for(int j=0;j<d;j++)cols[j]=reduce(br(x,1<<j),H);
  for(int i=0;i<d;i++){
   int eq=0;
   for(int j=0;j<d;j++)eq|=((cols[j]>>i)&1)<<j;
   adjoin(N,eq);
  }
 }
 return N.size()+H.size()==size_t(d);
}
set<V> seen;
map<V,int> cart;
void recurse(const V& B){
 if(!seen.insert(B).second)return;
 if(nil(B)){
  if(selfnorm(B)){int i=cart.size();cart.emplace(B,i);}
  return;
 }
 for(int x:span(B))if(x){
  V Vx;
  for(int y:B)Vx.push_back(mv(F[x],y));
  V K=ker(Vx);
  if(K.size()==B.size())continue;
  V H;
  for(int z:K)adjoin(H,mv(B,z));
  recurse(H);
 }
}
struct DSU{
 V p; void init(int n){p.resize(n);iota(p.begin(),p.end(),0);}
 int root(int i){return p[i]==i?i:p[i]=root(p[i]);}
 void join(int x,int y){x=root(x);y=root(y);if(x!=y)p[max(x,y)]=min(x,y);}
} dc,dt,de;
V tor;
M envelope,et;
map<V,int> ei;
V square(V X){V Y;for(int x:X)Y.push_back(mv(X,x));return Y;}
M words;
V gensBasis,dual;
ofstream rep;
int ng=2;
bool pairbasis(int x,int y,int t=0){
 V B;V l={x,y};M w;
 if(!adjoin(B,x)||!adjoin(B,y))return false;
 if(ng==3){if(!adjoin(B,t))return false;l.push_back(t);}
 for(int i=0;i<int(l.size())&&int(l.size())<d;i++)for(int j=0;j<ng;j++){
  int z=br(l[i],l[j]);if(adjoin(B,z)){l.push_back(z);w.push_back({i,j});}
 }
 if(l.size()!=size_t(d))return false;
 words=w;gensBasis=l;dual=V(d);
 V R=span(l);
 for(int i=0;i<q;i++)if(__builtin_popcount(R[i])==1)dual[__builtin_ctz(R[i])]=i;
 return true;
}
long long aut=0;
V active;
M indexH;
void test(int x,int y,int t=0){
 if(sig[x^y]!=sig[gensBasis[0]^gensBasis[1]])return;
 V l={x,y};
 if(ng==3){
  if(sig[t^x]!=sig[gensBasis[2]^gensBasis[0]]||sig[t^y]!=sig[gensBasis[2]^gensBasis[1]]||sig[t^x^y]!=sig[gensBasis[2]^gensBasis[0]^gensBasis[1]])return;
  l.push_back(t);
 }
 for(int i=ng;i<d;i++){
  int z=br(l[words[i-ng][0]],l[words[i-ng][1]]);
  if(sig[z]!=sig[gensBasis[i]]||sig[z^x]!=sig[gensBasis[i]^gensBasis[0]]||sig[z^y]!=sig[gensBasis[i]^gensBasis[1]])return;
  l.push_back(z);
 }
 if(canon(l).size()!=size_t(d))return;
 V U; for(int z:dual)U.push_back(mv(l,z));
 for(int i=0;i<d;i++)for(int j=0;j<i;j++)
  if(br(U[i],U[j])!=mv(U,br(1<<i,1<<j)))return;
 aut++;
 if(ng==2)rep<<"A "<<x<<" "<<y<<"\n";
 int count=0;
 for(int a:active)if(dc.root(a)==a){
  V H;for(int z:indexH[a])adjoin(H,mv(U,z));dc.join(a,cart.at(H));
  active[count++]=a;
 }
 active.resize(count);
 for(int z:tor)dt.join(z,mv(U,z));
 if(envelope.size()==size_t(d))return;
 for(int k=0;k<int(et.size());k++)if(de.root(k)==k){
  V Y(d),Z=U;
  for(int i=0;i<d;i++)Y[i]=mv(U,et[k][i]);
  for(int i=0;i<d;i++){
   int h=i;while(!(Z[h]>>i&1))h++;
   swap(Z[i],Z[h]);swap(Y[i],Y[h]);
   for(int j=0;j<d;j++)if(j!=i&&(Z[j]>>i&1)){Z[j]^=Z[i];Y[j]^=Y[i];}
  }
  de.join(k,ei.at(Y));
 }
}
void init(){
 cin>>d;assert(d>0&&d<=16);q=1<<d;
 A.assign(q,V(d));F=A;sig.resize(q);
 for(int i=0;i<d;i++)for(int j=0;j<d;j++)cin>>A[1<<i][j];
 map<V,int> codes;
 for(int x=0;x<q;x++){
  if(__builtin_popcount(x)>1)for(int i=0;i<d;i++)A[x][i]=A[x&(x-1)][i]^A[x&-x][i];
  V B=A[x],s;
  for(int j=0;j<=4;j++){
   s.push_back(ker(B).size());
   V C=B;
   for(int k=0;k<d;k++)C[k]^=1<<k;
   s.push_back(ker(C).size());
   for(int k=0;k<d;k++)C[k]=B[k]^A[x][k];
   s.push_back(ker(C).size());
   if(j==1&&x&&B==A[x])tor.push_back(x);
   if(j<4)B=square(B);
  }
  F[x]=B;
  if(!codes.count(s)){
    int ix=classes.size();codes[s]=ix;classes.emplace_back();
  }
  sig[x]=codes[s];classes[sig[x]].push_back(x);
 }
 V B;for(int i=0;i<d;i++)B.push_back(1<<i);
 recurse(canon(B)); dc.init(cart.size());dt.init(q);
 map<int,V> piv;
 auto extend=[&](V u){
   V v=u;
   for(int j=d-1;j>=0;j--)while(u[j]){
    int h=d*j+31-__builtin_clz(u[j]);
    if(!piv.count(h)){piv[h]=u;envelope.push_back(v);return;}
    for(int k=0;k<=j;k++)u[k]^=piv[h][k];
   }
 };
 for(int i=0;i<d;i++)extend(A[1<<i]);
 for(int i=0;i<int(envelope.size());i++)extend(square(envelope[i]));
 assert(envelope.size()<31);
 V E(d);
 for(int j=1;j<(1<<envelope.size());j++){
  int k=__builtin_ctz(j);
  for(int i=0;i<d;i++)E[i]^=envelope[k][i];
  if(square(E)==E){ei.emplace(E,et.size());et.push_back(E);}
 }
 de.init(et.size());
}
int main(int argc,char**argv){
 assert(argc==2);
 init();
 int id=stoi(argv[1]);
 long long best=LLONG_MAX;
 rep.open("fin/"+to_string(id)+".orbits");
 assert(rep.good());
 indexH.resize(cart.size());
 for(auto& c:cart){active.push_back(c.second);indexH[c.second]=c.first;}
 if(id!=8&&id!=12&&id!=21){
  mt19937 gen(37);
  vector<pair<int,pair<int,int>>> pairs;
  for(int i=1;i<int(classes.size());i++)for(int j=1;j<=i;j++)
   pairs.push_back({int(classes[i].size()*classes[j].size()),{i,j}});
  sort(pairs.begin(),pairs.end());
  for(auto p:pairs){
    auto &X=classes[p.second.first],&Y=classes[p.second.second];
    for(int k=0;k<18;k++){
      int x=X[gen()%X.size()],y=Y[gen()%Y.size()];
      if(pairbasis(x,y)){best=p.first;break;}
    }
    if(!gensBasis.empty())break;
  }
  assert(!gensBasis.empty());
  rep<<"G "<<gensBasis[0]<<" "<<gensBasis[1]<<"\n";
  for(int x:classes[sig[gensBasis[0]]])for(int y:classes[sig[gensBasis[1]]])test(x,y);
  assert(aut>0);
 }else{
  ng=3; mt19937 gen(37);
  for(int k=0;k<200000;k++){
   int x=1+gen()%(q-1),y=1+gen()%(q-1),z=1+gen()%(q-1);
   long long b=classes[sig[x]].size()*classes[sig[y]].size()*classes[sig[z]].size();
   if(b<best&&pairbasis(x,y,z))best=b;
  }
  assert(!gensBasis.empty());
  rep<<"G "<<gensBasis[0]<<" "<<gensBasis[1]<<" "<<gensBasis[2]<<"\n";
  for(int x:classes[sig[gensBasis[0]]])for(int y:classes[sig[gensBasis[1]]])for(int z:classes[sig[gensBasis[2]]])test(x,y,z);
  assert(aut==1451520);
 }
 map<int,pair<int,int>> hh;
 for(auto& c:cart){auto& h=hh[c.first.size()];h.first++;h.second+=(dc.root(c.second)==c.second);}
 int ot=0,oe=0;
 for(int t:tor)ot+=(dt.root(t)==t);
 for(int i=0;i<int(et.size());i++)oe+=(de.root(i)==i);
 if(envelope.size()==size_t(d))oe=ot;
 auto show=[&](string str,const V& B,int n){
  rep<<str<<" "<<n; for(int u:B)rep<<" "<<u;rep<<"\n";
 };
 map<int,int> counts;
 for(auto c:cart)counts[dc.root(c.second)]++;
 for(auto c:counts)show("H",indexH[c.first],c.second);
 counts.clear();
 for(int u:tor)counts[dt.root(u)]++;
 for(auto c:counts)show("L",V{c.first},c.second);
 if(envelope.size()!=size_t(d)){
  counts.clear();
  for(int i=0;i<int(et.size());i++)counts[de.root(i)]++;
  for(auto c:counts)show("E",et[c.first],c.second);
 }
 cout<<id<<" "<<aut<<" "<<tor.size()<<" "<<ot<<" "<<et.size()<<" "<<oe;
 for(auto h:hh)cout<<" "<<h.first<<" "<<h.second.first<<" "<<h.second.second;
 cout<<endl;
}
