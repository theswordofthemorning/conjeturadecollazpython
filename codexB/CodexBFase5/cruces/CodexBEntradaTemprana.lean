import CodexBClasesCriticas
import CodexBCubreHastaVeintiocho
import CodexBNadieAntesDe16

/- Codex B · Basta la condición de pendiente de los prefijos.
   Las cinco primeras cifras ternarias detectan la incompatibilidad
   incluso antes de consultar la lista de los 6800 padres. -/
namespace CodexBEntradaTemprana
open Salidas (T iterar)
open Reinicios (peso)
open CodexBClasesCriticas (clases pertenece tritos)
open CodexBEncuentroDieciseis (viajero en)
open CodexBPasoPermitido (alto cola siguiente)
open CodexBMapaDeBits (cubreLista)
set_option maxRecDepth 30000
set_option maxHeartbeats 200000000

def marca := 3533694155884942010316783209575674870737471661426862119002241229391986688
theorem marca_ok : marca=cubreLista (clases.map fun a=>a.1%243) := by decide +kernel

def ajeno (z m : ℕ) :=
  if m%243=0 then !marca.testBit (z%243)
  else decide (m*(243/m)=243) && clases.all (fun a=>z%m != a.1%m)

def prueba : ℕ → ℕ → ℕ → ℕ → Bool
  | 0,_,_,_ => true
  | d+1,z,m,b =>
    let rama := fun v=>
      let a := m*3^(v%2)
      if 2*b<a then ajeno (T v) a && prueba d (T v) a (2*b) else true
    rama z && rama (z+m)

theorem cálculo : prueba 16 0 1 1=true := by decide +kernel

attribute [local irreducible] T iterar peso QuinceMenos.pendientes marca clases
variable {x z m b n d i : ℕ}

theorem separa (a : ajeno z m=true) (n : ℕ) : ¬pertenece (z+m*n) := by
  rintro ⟨u,h,t⟩
  have c := List.all_eq_true.mp tritos u h
  rw [Bool.and_eq_true,decide_eq_true_eq] at c
  have e : (z+m*n)%243=u.1%243 := by
    rw [←t,Nat.mod_mod_of_dvd _ (show 243∣3^u.2 from pow_dvd_pow 3
      (show 5≤u.2 by have := c.1.1;omega))]
  unfold ajeno at a
  split at a
  · rename_i g
    obtain ⟨l,rfl⟩ := Nat.dvd_of_mod_eq_zero g
    rw [mul_assoc,Nat.add_mul_mod_self_left] at e
    rw [e,marca_ok,CodexBNadieAntesDe16.presente
      (List.mem_map.mpr ⟨u,h,rfl⟩)] at a
    contradiction
  rw [Bool.and_eq_true,decide_eq_true_eq] at a
  have f := List.all_eq_true.mp a.2 u h
  have g : (z+m*n)%m=u.1%m := Nat.ModEq.of_dvd (show m∣243 from ⟨_,a.1.symm⟩) e
  rw [Nat.add_mul_mod_self_left] at g
  simp [g] at f

theorem evita (a : alto d (z+m*n) m b) (h : prueba d z m b=true) (o : 0 < i)
    (l : i≤d) : ¬pertenece (iterar i (z+m*n)) := by
  induction d generalizing z m n b i with
  | zero => omega
  | succ d ih =>
    rw [prueba,Bool.and_eq_true] at h
    let v := z+m*(n%2)
    have f : z+m*n=v+2*m*(n/2) := by
      unfold v
      calc
        _ = z+m*(n%2+2*(n/2)) := by rw [Nat.mod_add_div]
        _ = _ := by ring
    rw [f] at a ⊢
    obtain ⟨u,g⟩ := cola a
    have t : (v+2*m*(n/2))%2=v%2 := by rw [mul_assoc,Nat.add_mul_mod_self_left]
    rw [t] at u g
    have c : (if 2*b<m*3^(v%2) then
        ajeno (T v) (m*3^(v%2)) && prueba d (T v) (m*3^(v%2)) (2*b) else true)=true := by
      rcases Nat.mod_two_eq_zero_or_one n with p|p
      · rw [show v=z by rw [show v=z+m*(n%2) from rfl,p,mul_zero,add_zero]]
        exact h.1
      rw [show v=z+m by rw [show v=z+m*(n%2) from rfl,p,mul_one]]
      exact h.2
    rw [ite_eq_left u,Bool.and_eq_true] at c
    obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero o.ne'
    rw [iterar,siguiente]
    rw [siguiente] at g
    cases j with
    | zero => rw [iterar];exact separa c.1 _
    | succ j => exact ih g c.2 (by omega) (by omega)

theorem temprano (p : viajero x) (o : 0 < i) (l : i≤16) : ¬pertenece (iterar i x) := by
  obtain ⟨_,_,u,_⟩ := CodexBArranque.rasgo (CodexBPadresAltos.todas p)
  have a : alto 16 (0+1*x) 1 1 := by
    intro j t h
    rw [one_mul,zero_add,one_mul,one_mul,CodexBNudoDeV.origen (en p),
      CodexBArranque.traslada _ h]
    exact u j t h
  simpa only [one_mul,zero_add] using evita a cálculo o l

end CodexBEntradaTemprana
#print axioms CodexBEntradaTemprana.cálculo
#print axioms CodexBEntradaTemprana.evita
#print axioms CodexBEntradaTemprana.temprano
