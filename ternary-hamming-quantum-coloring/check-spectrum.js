// Exact integer spectral regression; the all-order proof is in README.md.
function C(n,k){
 if(k<0||k>n)return 0n;
 let v=1n;
 for(let i=1;i<=k;i++)v=v*BigInt(n-i+1)/BigInt(i);
 return v;
}
let count=0;
for(let m=1;m<=40;m++){
 const n=3*m;
 for(let j=0;j<=n;j++){
  let num=0n;
  for(let k=0;k<=j;k++)num+=C(m,j-k)*C(2*m,k)*(-1n)**BigInt(k)*2n**BigInt(j-k);
  const den=C(n,j)*2n**BigInt(j),s=num*BigInt(2*(n-1));
  if(j===2?s!==-den:j>=5?(s<=-den||s>=den):s<=-den)throw Error([n,j].join());
  count++;
 }
}
console.log(count);
