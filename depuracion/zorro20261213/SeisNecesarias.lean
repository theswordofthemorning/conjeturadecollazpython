/- La cota log₂(3^w) truncada más seis no admite una constante menor
   para el enlace directo con espera arbitraria. -/
import ParesEnPie
import EjemplosArbol
namespace RamaImpar
open Salidas Reinicios
set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

theorem treintaDos : ∀ i : Fin 32,
    let n := 3+72*i.val
    (∃ j : Fin 9, iterar j.val n<n ∧ 3^peso j.val n≤2^j.val) ∨
      limpia 8 n 13 0 (peso 8 n+2) (iterar 8 n)=true := by decide +kernel

theorem bajaClase {n j : Nat} (l : j≤8) (y : iterar j n<n)
    (w : 3^peso j n≤2^j) (t : Nat) :
    iterar j (n+9*2^8*t)<n+9*2^8*t := by
  have z : 9*2^8*t=2^j*(9*2^(8-j)*t) := by
    rw [show 2^j*(9*2^(8-j)*t)=2^j*2^(8-j)*(9*t) by ac_rfl,←Nat.pow_add,
        show j+(8-j)=8 by omega]
    ac_rfl
  rw [z,(alzar j _ _).1]
  exact Nat.add_lt_add_of_lt_of_le y (Nat.mul_le_mul_right _ w)

theorem noOcho (t : Nat) (a : ∀ j, j≤8 → 3+72*t≤iterar j (3+72*t)) :
    ¬Directa (3+72*t) 8 := by
  let i : Fin 32 := ⟨t%32,by omega⟩
  let n := 3+72*i.val
  have v : 3+72*t=n+9*2^8*(t/32) := by unfold n i; simp; omega
  rw [v] at a ⊢
  rcases treintaDos i with h|h
  · obtain ⟨j,b,c⟩ := h
    have x : j.val≤8 := by omega
    exact False.elim (Nat.not_lt_of_ge (a _ x) (bajaClase x b c _))
  have p : 0<n := by unfold n; omega
  have e : ¬PotencialF n 8 := soloIdentidad p h
  intro d
  rw [directaListo (by omega),(alzarNueve 8 n _).1,(alzarNueve 8 n _).2] at d
  exact e (potencialDeListo (iterarPos p 8) d)

theorem cincoNoBastan (t H : Nat) (lo : 3≤H) (hi : H≤8) :
    ¬Adelanto (3+72*t) H := by
  intro h
  obtain ⟨i,_,b⟩ := h 8
  obtain ⟨a,d⟩ := b 0
  have v : 3+72*t+9*2^H*(i+2^8*0)=3+72*(t+2^(H-3)*i) := by
    rw [Nat.mul_zero,Nat.add_zero,Nat.mul_add,←Nat.add_assoc,
        show 9*2^H*i=72*(2^(H-3)*i) by
          rw [show 72*(2^(H-3)*i)=9*(2^3*2^(H-3))*i by rw [show 72=9*2^3 by decide]; ac_rfl,
             ←Nat.pow_add,show 3+(H-3)=H by omega]]
  rw [v] at a d
  have f := avanza a (8-H)
  rw [show H+(8-H)=8 by omega] at f
  exact noOcho _ (fun j l => d j (by omega)) f

theorem seisBastan : Firme 3 3 ∧ (3^peso 3 3).log2=3 ∧
    1947=3+72*27 ∧ Adelanto 1947 9 := by
  refine ⟨firme (by unfold EnPie; decide +kernel),by decide +kernel,by decide,?_⟩
  apply adelanto (by decide) (by unfold EnPie; decide +kernel)
  apply daDirecta
  exact ⟨1095,5,by decide,by decide,by unfold Alcanza; decide +kernel⟩

#print axioms treintaDos
#print axioms cincoNoBastan
#print axioms seisBastan
end RamaImpar
