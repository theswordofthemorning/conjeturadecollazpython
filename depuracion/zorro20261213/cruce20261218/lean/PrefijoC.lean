import Letras

/-! Ratón y Leonas. La palabra 10101 y los tres tamaños de certificado
  del prefijo par, impar, par de peso 11. Los relojes del visitante
  en el sitio derecho son 12, 15 y 23. -/
namespace PrefijoC
open Salidas Reinicios PrecioLateral Precio Cota IgualdadIdentitaria QuinceMenos Letras
set_option maxHeartbeats 2000000

theorem lecturas :
    descifra false true [false,true,false,true] = ([false,true,false,true],true) ∧
    descifra true true [false,true,false,true] = ([true,true,false,false],true) := by
  decide +kernel

theorem pip (x : Nat) (a : x%16=2) :
    palabra 4 x = [false,true,false,true] ∧ 16*iterar 4 x = 9*x+14 := by
  have h : x%2=0 := by omega
  have p : x/2%2=1 := by omega
  have q : (3*(x/2)+1)/2%2=0 := by omega
  have z : (3*(x/2)+1)/2/2%2=1 := by omega
  simp [palabra,Letras.bit,iterar,T,h,p,q,z]
  omega

theorem iipp (x : Nat) (a : x%16=3) :
    palabra 4 x = [true,true,false,false] ∧ 16*iterar 4 x = 9*x+5 := by
  have h : x%2=1 := by omega
  have p : (3*x+1)/2%2=1 := by omega
  have q : (3*((3*x+1)/2)+1)/2%2=0 := by omega
  have z : (3*((3*x+1)/2)+1)/2/2%2=0 := by omega
  simp [palabra,Letras.bit,iterar,T,h,p,q,z]
  omega

theorem pipp (x : Nat) (a : x%16=10) : 16*iterar 4 x = 3*x+2 := by
  have h : x%2=0 := by omega
  have p : x/2%2=1 := by omega
  have q : (3*(x/2)+1)/2%2=0 := by omega
  have z : (3*(x/2)+1)/2/2%2=0 := by omega
  simp [iterar,T,h,p,q,z]
  omega

def tiene (y : Nat) :=
  y % 6561 = 3485 ∨ y % 59049 = 34022 ∨ y % 14348907 = 14331953

theorem derecho {y : Nat} (h : tiene y) :
    ∃ m j, (j=12 ∨ j=15 ∨ j=23) ∧ 0 < m ∧ 8*m ≤ 5*y ∧ iterar j m=3*y+2 := by
  rcases h with h|h|h
  · refine ⟨2175+4096*(y/6561),12,.inl rfl,by omega,by omega,?_⟩
    have u := afin (k:=12) (r:=2175) (s:=9) (x:=10457) (by decide +kernel) 1 (y/6561)
    change iterar 12 (2175+4096*(y/6561)) = 10457+19683*(y/6561) at u
    omega
  · refine ⟨18879+32768*(y/59049),15,.inr (.inl rfl),by omega,by omega,?_⟩
    have u := afin (k:=15) (r:=18879) (s:=11) (x:=102068) (by decide +kernel) 1 (y/59049)
    change iterar 15 (18879+32768*(y/59049)) = 102068+177147*(y/59049) at u
    omega
  · refine ⟨8378695+8388608*(y/14348907),23,.inr (.inr rfl),by omega,by omega,?_⟩
    have u := afin (k:=23) (r:=8378695) (s:=16) (x:=42995861)
      (by decide +kernel) 1 (y/14348907)
    change iterar 23 (8378695+8388608*(y/14348907)) = 42995861+43046721*(y/14348907) at u
    omega

theorem terna {y n j : Nat} (hy : iterar j n=y) (h : tiene y) (p : 5*y < 8*n) :
    Baja n := by
  have g : y%3=2 := by unfold tiene at h; omega
  obtain ⟨s,e⟩ := elige (by omega : y%3≠0)
  obtain ⟨k,hk⟩ := alcanza e
  by_cases b : s=0
  · have a : 0 < y/3 := by unfold tiene at h; omega
    rw [lado, ite_eq_left b] at hk
    exact ⟨y/3,a,by omega,encuentro (i:=j+k) (j:=k) (by rw [sumar,hy,hk])⟩
  obtain ⟨m,i,_,hm,hs,u⟩ := derecho h
  rw [lado, ite_eq_right b,g] at hk
  exact ⟨m,hm,by omega,encuentro (i:=j+k) (j:=i+k) (by rw [sumar,sumar,hy,u,hk])⟩

def profundidad (r : Nat) : Nat :=
  let a := 9*x0 r+14
  if a%6561=(16*3485)%6561 then 8 else
  if a%59049=(16*34022)%59049 then 10 else
  if a%14348907=(16*14331953)%14348907 then 15 else 0

def grupo (r : Nat) := if peso 16 r=11 then profundidad r else 0

theorem permiso {r t : Nat} (h : 0 < grupo r) (e : (iterar 16 (inicio r t))%16=2) :
    tiene (iterar 20 (inicio r t)) := by
  have u : peso 16 r=11 := by unfold grupo at h; split at h <;> omega
  have a := (pip _ e).2
  rw [show 20=16+4 by rfl, sumar]
  have := (prefijo r t).1
  rw [salto,u,show 3^11*9=1594323 by decide] at this
  rw [grupo,ite_eq_left u] at h
  unfold tiene
  unfold profundidad at h
  dsimp only at h
  split at h
  · left
    omega
  split at h
  · right; left
    omega
  split at h
  · right; right
    omega
  omega

theorem reduce {r t : Nat} (h : 0 < grupo r) (hr : 91≤r) (hx : 100*x0 r ≤ 276*r)
    (hp : iterar 16 (inicio r t)%8=2) : Baja (inicio r t) := by
  have u : peso 16 r=11 := by unfold grupo at h; split at h <;> omega
  have a := (prefijo r t).1
  rw [salto,u,show 3^11*9=1594323 by decide] at a
  by_cases e : iterar 16 (inicio r t)%16=2
  · apply terna (j:=20) rfl (permiso h e)
    have b := (pip _ e).2
    rw [show 20=16+4 by rfl, sumar]
    unfold inicio at *
    omega
  have p := pipp _ (show iterar 16 (inicio r t)%16=10 by omega)
  refine ⟨iterar (16+4) (inicio r t), BasesPadres.positivo _ _ (by unfold inicio; omega),
    ?_,adelante _ _⟩
  rw [sumar]
  unfold inicio at *
  omega

#print axioms lecturas
#print axioms pip
#print axioms iipp
#print axioms pipp
#print axioms derecho
#print axioms terna
#print axioms permiso
#print axioms reduce
end PrefijoC
