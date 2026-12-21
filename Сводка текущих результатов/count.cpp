// Counts nonzero X with ad(X)^2=ad(X) and with ad(X)^2=0 over F2.
#include <bits/stdc++.h>
using namespace std;
using u=uint32_t;
u a[32][32]; int d;
u bracket(u x,u y){
 u v=0;
 for(;x;x&=x-1){
  auto b=a[__builtin_ctz(x)];
  for(u k=y;k;k&=k-1)v^=b[__builtin_ctz(k)];
 }
 return v;
}
u row(u x,u z){return bracket(x,bracket(x,z));}
bool test(u x,u mult){
 for(int i=0;i<d;i++){
  u v=bracket(x,1U<<i);
  if(bracket(x,v)!=mult*v)return false;
 }
 return true;
}
int main(){
 cin>>d;assert(d>0&&d<=31);
 for(int i=0;i<d;i++)for(int j=0;j<d;j++)cin>>a[i][j];
 u r=1;
 for(int k=0;k<d;k++){
  u b=1U<<k;
  if(count(a[k],a[k]+d,0u)<count(a[__builtin_ctz(r)],a[__builtin_ctz(r)]+d,0u))r=b;
 }
 int cut=d/2;
 u m=1U<<cut;
 vector<u> row0(m),row1(m),idx(m),flips(m);
 for(u j=0;j<m;j++){
  u v=idx[j]=j^(j>>1);
  if(j)flips[j]=__builtin_ctz(j);
  row0[j]=row(v,r);row1[j]=row0[j]^bracket(v,r);
 }
 long long n0=0,n1=0;
 for(u h=0;h<(1U<<d);h+=m){
  u f=row(h,r),g=bracket(h,r),cross[32];
  for(int t=0;t<cut;t++)cross[t]=bracket(bracket(1U<<t,h),r);
  for(u j=0;j<m;j++){
   if(j)f^=cross[flips[j]];
   if(row0[j]==f&&(h||j)&&test(h^idx[j],0))++n0;
   if(row1[j]==(f^g)&&(h||j)&&test(h^idx[j],1))++n1;
  }
 }
 cout<<n0<<" "<<n1<<endl;
}
