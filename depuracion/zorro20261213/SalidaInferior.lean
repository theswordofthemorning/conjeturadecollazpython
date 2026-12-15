/- En los padres pendientes desaparecen el nivel del centro y todos
   los superiores. Sólo se miran los niveles de uno al número de pares. -/
import PrefijosSalida
namespace RamaImpar
open Salidas Reinicios
set_option maxHeartbeats 2400000
attribute [local irreducible] iterar peso T QuinceMenos.pendientes

theorem porInferiores {n s q x h : Nat} (p : n%589824 ∈ QuinceMenos.pendientes)
    (v : Altos.altos (n%589824)=true)
    (r : iterar 16 n+1=2^s*q) (c : x+1=3^s*q)
    (hs : 4*(h-peso h x)+17≤s) :
    Directa n (16+s+h) ↔ ∃ k, 1≤k ∧ k≤h-peso h x ∧
      (8≤k ∨ admite28 n (12-k)) ∧ iterar h (3^(s-k)*q-1)=iterar h x := by
  have lo := pesoPendiente p
  have d : 2^12 ∣ iterar 16 n+1 := by
    rw [r]
    exact Nat.dvd_mul_right_of_dvd (Nat.pow_dvd_pow 2 (by omega : 12≤s)) _
  have a := Altos.siete v p d
  rw [porEncuentros r c hs]
  constructor
  · rintro (g|⟨L,b,l,f,t⟩)
    · omega
    have u : L<s := Nat.lt_of_not_ge (fun e => a _ (by omega) (by omega) f)
    refine ⟨s-L,by omega,by omega,Or.inr ?_,?_⟩
    · rw [show 12-(s-L)=L-(s-12) by omega]; exact f
    · rw [show s-(s-L)=L by omega]; exact t
  · rintro ⟨k,b,l,f,t⟩
    refine Or.inr ⟨s-k,by omega,by omega,?_,t⟩
    rw [show s-k-(s-12)=12-k by omega]
    rcases f with g|g
    · intro e; omega
    · exact g

#print axioms porInferiores
end RamaImpar
