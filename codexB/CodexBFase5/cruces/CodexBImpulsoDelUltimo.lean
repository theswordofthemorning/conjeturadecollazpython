import CodexBExactamenteDoscientosNoventaYOcho

/- Codex B · Al salir de la lista de cruces se pueden imponer
   tres pasos par, impar, par y después tantos impares como se quiera. -/
namespace CodexBImpulsoDelUltimo
open Salidas (T iterar sumar)
open Reinicios (peso)
open CodexBArranque (Padre P traslada)
open CodexBNudoDeV (En origen dentro)
open CodexBCadenasDeVeintisiete (fin PadreW)
open CodexBVeintiochoNecesario (muy_alto)
open CodexBMargenDeDiez (alta)
open CodexBTestigoPrecio (unos)
open CodexBUnResiduoPorSalida (indice)
open CodexBAjusteEnlace (rectangulo)
attribute [local irreducible] T iterar peso QuinceMenos.pendientes
variable {x y z n i k : ℕ} {r : PadreW}
set_option maxHeartbeats 1200000

def lanza (n x : ℕ) := 2^(n+3)∣3*iterar 16 x+10

theorem ajuste (r : PadreW) (n : ℕ) :
    ∃ u<2^(n+3), ∀ k, lanza n (P r.val (u+2^(n+3)*k)) := by
  let m := 3^(2+peso 16 r.val+1)
  let a := 3*iterar 16 r.val+10
  let b := 2^(n+3)
  have h : m.Coprime b := Nat.Coprime.pow _ _ (by decide : Nat.Coprime 3 2)
  have p : 0<m := by unfold m;positivity
  have q : 0<b := by unfold b;positivity
  have qb : 1<b := Nat.one_lt_pow (by omega) (by decide : 1<2)
  obtain ⟨u,_,v,_,e⟩ := rectangulo h p q p qb
  rw [zero_add] at e
  let c := b-a%b
  have g : b∣a+m*(u*c) := by
    rw [←mul_assoc,e,add_mul,one_mul,←add_assoc]
    have d : b∣a+c := by
      have t := Nat.mod_add_div a b
      have f := Nat.mod_lt a q
      refine ⟨a/b+1,?_⟩
      unfold c;rw [Nat.mul_succ];omega
    exact dvd_add d (dvd_mul_of_dvd_left (dvd_mul_right _ _) _)
  let j := u*c%b
  have d : b∣a+m*j := by
    have f := Nat.mod_add_div (u*c) b
    rw [←f,mul_add,←add_assoc,mul_left_comm m b] at g
    exact (Nat.dvd_add_iff_left (dvd_mul_right _ _)).mpr g
  refine ⟨j,Nat.mod_lt _ q,fun k=>?_⟩
  unfold lanza
  rw [indice,show 3*(iterar 16 r.val+3^(2+peso 16 r.val)*(j+2^(n+3)*k))+10
    =a+m*j+b*(m*k) by unfold a m b;rw [pow_succ];ring]
  exact dvd_add d (dvd_mul_right _ _)

theorem paridad (p : lanza n x) : iterar 16 x%8=2 := by
  have h : 8∣3*iterar 16 x+10 :=
    dvd_trans (pow_dvd_pow 2 (show 3≤n+3 by omega)) p
  omega

theorem tres (p : z%8=2) :
    8*(iterar 3 z+1)=3*z+10 ∧ peso 3 z=1 := by
  have a : z%2=0 := by omega
  have b : z/2%2=1 := by omega
  have c : (3*(z/2)+1)/2%2=0 := by omega
  simp only [iterar,T,peso,a,b,c,ite_true,ite_false,
    show (1:ℕ)≠0 by decide,and_true]
  omega

theorem salida (p : lanza n x) :
    2^n∣iterar 19 x+1 ∧ peso 19 x=peso 16 x+1 := by
  obtain ⟨h,g⟩ := tres (paridad p)
  unfold lanza at p
  rw [pow_add,mul_comm (2^n),←h] at p
  rw [show 19=16+3 by rfl,sumar,Cota.sumaPeso,g]
  exact ⟨(mul_dvd_mul_iff_left (by decide : (8:ℕ)≠0)).mp p,rfl⟩

theorem racha (t : 2^n∣z+1) (u : i≤n) :
    z ≤ iterar i z ∧ peso i z=i := by
  obtain ⟨k,e⟩ := dvd_trans (pow_dvd_pow 2 u) t
  cases k with
  | zero => simp at e
  | succ j =>
    obtain ⟨b,h⟩ := unos i j
    rw [←e,Nat.add_sub_cancel] at b h
    have := Nat.mul_le_mul_right (j+1) (Nat.pow_le_pow_left (by decide : 2≤3) i)
    exact ⟨by omega,h⟩

theorem para (e : En r.val x) (p : lanza n x) (l : 8≤n) : fin x := by
  rintro ⟨z,c⟩
  obtain ⟨a,b⟩ := salida p
  have t := c.impares
  have w := (CodexBCincoPuertas.ancho e).1
  have v : peso 16 x=peso 16 r.val := by rw [origen e,traslada _ le_rfl]
  rw [show 27=19+8 by rfl,Cota.sumaPeso,b,(racha a l).2,v] at t
  omega

theorem margen (p : lanza n x) (w : peso 16 x=16) : alta 0 (19+n) x := by
  intro i a l
  rw [pow_zero,pow_zero,one_mul,one_mul]
  rcases le_or_gt i 19 with h|h
  · exact muy_alto a (by omega) w
  obtain ⟨j,t⟩ := Nat.exists_eq_add_of_le h.le
  have d := (racha (salida p).1 (i:=j) (by omega)).1
  have f := muy_alto (d:=19) (by decide) (by decide) w
  rw [t,sumar];omega

end CodexBImpulsoDelUltimo
#print axioms CodexBImpulsoDelUltimo.ajuste
#print axioms CodexBImpulsoDelUltimo.salida
#print axioms CodexBImpulsoDelUltimo.para
#print axioms CodexBImpulsoDelUltimo.margen
