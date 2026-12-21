import Corte197

/- Extender un prefijo de 54 pasos y 49 impares. Los dos remates de
   334 pasos sirven para todo el parámetro, antes de mirar la paridad. -/
set_option exponentiation.threshold 512
set_option maxRecDepth 8192
namespace FinalDos
open Salidas Reinicios HuellaPar ImparesSocio
variable {r j m a b d x W : ℕ}

def fila (r j t : ℕ) := r+2^j*(9*t)

theorem alinea (r j m d : ℕ) : ∃ t<2^d, ∀ q,
    2^d ∣ iterar j (fila r j (t+2^d*q))+m := by
  obtain ⟨z,u⟩ := resuelve ((show Nat.Coprime 3 2 by decide).pow (peso j r+2) d)
    (by positivity) (iterar j r+m)
  refine ⟨z%2^d,Nat.mod_lt _ (by positivity),fun q => ?_⟩
  have c : z%2^d+2^d*q ≡ z [MOD 2^d] := by
    unfold Nat.ModEq
    rw [Nat.add_mul_mod_self_left,Nat.mod_mod]
  have t := (((c.mul_left (3^(peso j r+2))).add_right
    (iterar j r+m)).dvd_iff (dvd_refl _)).mpr u
  rw [fila,(alzar _ _ _).1]
  rw [pow_add,mul_assoc,show 3^2=9 by decide] at t
  rwa [add_comm (iterar j r),add_assoc]

theorem tramo_peso (r j m d : ℕ) : ∃ t<2^d,
    peso (j+d) (fila r j t)=peso j r+PuenteFases.peso d m := by
  obtain ⟨t,w,f⟩ := alinea r j m d
  have p := f 0
  rw [mul_zero,add_zero] at p
  obtain ⟨u,h⟩ := p
  refine ⟨t,w,?_⟩
  rw [Cota.sumaPeso,misma_paridad h]
  exact congrArg (·+PuenteFases.peso d m) (alzar j r (9*t)).2

theorem antes (h : 11≤peso 16 r) :
    ∃ u<2^38, peso 54 (fila r 16 u)=49 := by
  have l := Cota.tope 16 r
  let a := 49-peso 16 r
  let b := peso 16 r-11
  have w : a+b=38 := by unfold a b;omega
  obtain ⟨t,k,p⟩ := tramo_peso r 16 1 a
  obtain ⟨v,g,f⟩ := tramo_peso (fila r 16 t) (16+a) 0 b
  have u : PuenteFases.peso b 0=0 := by
    simpa using (dobles b 0).2
  rw [p,(fijo _).2,u,show 16+a+b=54 by omega] at f
  refine ⟨t+2^a*v,?_,?_⟩
  · rw [←w,pow_add]
    have d := Nat.mul_le_mul_left (2^a) g
    rw [Nat.mul_succ] at d
    omega
  · rw [show fila r 16 (t+2^a*v)=fila (fila r 16 t) (16+a) v by
      unfold fila;rw [pow_add];ring,f]
    unfold a;omega

theorem prolongar (h : 0<r) (w : peso 54 r=49) (l : llega 197 334 m)
    (v : 3^197*m≤5*2^334) :
    ∃ t<2^334, ∀ q, let x := fila r 54 (t+2^334*q)
                    peso 388 x=246 ∧ sitio x (iterar 388 x) := by
  obtain ⟨t,g,f⟩ := alinea r 54 m 334
  refine ⟨t,g,fun q => ?_⟩
  obtain ⟨u,z⟩ := f q
  apply datos (by unfold fila;omega) _ (by decide : 54≤54) (by decide : 54+334=388) l v z
  exact (alzar _ _ _).2.trans w

set_option maxHeartbeats 3000000 in
theorem dos_rutas :
    (llega 197 334 7296799 ∧ 3^197*7296799≤5*2^334) ∧
    (llega 197 334 7546631 ∧ 3^197*7546631≤5*2^334) := by
  unfold llega
  decide +kernel

def propiedad (x : ℕ) : Prop :=
  peso 388 x=246 ∧ x < iterar 389 x ∧
  (∃ y>0, 10000*y<x ∧ iterar 298 y=iterar 389 x) ∧
  (∃ y>0, y<x ∧ iterar 64 y=iterar 389 x) ∧
  cita x x 389

theorem en_cada_padre (h : 0<r) (w : 11≤peso 16 r) :
    ∃ t<2^372, ∀ q, propiedad (r+589824*(t+2^372*q)) := by
  obtain ⟨u,g,p⟩ := antes w
  obtain ⟨v,f,z⟩ := prolongar (by unfold fila;omega) p dos_rutas.1.1 dos_rutas.1.2
  refine ⟨u+2^38*v,?_,fun q => ?_⟩
  · norm_num at g f ⊢
    omega
  · have e : r+589824*(u+2^38*v+2^372*q)=fila (fila r 16 u) 54 (v+2^334*q) := by
      unfold fila;ring
    rw [e]
    obtain ⟨j,a⟩ := z q
    obtain ⟨t,n,c,b,_⟩ := paso389 a
    exact ⟨j,b,t,n,c⟩

#print axioms alinea
#print axioms antes
#print axioms prolongar
#print axioms dos_rutas
#print axioms en_cada_padre
end FinalDos
