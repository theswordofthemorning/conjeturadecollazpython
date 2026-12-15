/- Unión de la certificación sobre las clases y el argumento general. -/
import AltosLotes
import SalidaInferior
namespace RamaImpar
open Salidas Reinicios
set_option maxHeartbeats 2600000
attribute [local irreducible] iterar peso T QuinceMenos.pendientes

theorem nivelesRatón {n s q x h : Nat}
    (p : n%589824 ∈ QuinceMenos.pendientes)
    (r : iterar 16 n+1=2^s*q) (c : x+1=3^s*q)
    (hs : 4*(h-peso h x)+17≤s) :
    Directa n (16+s+h) ↔ ∃ k, 1≤k ∧ k≤h-peso h x ∧
      (8≤k ∨ admite28 n (12-k)) ∧ iterar h (3^(s-k)*q-1)=iterar h x :=
  porInferiores p (List.all_eq_true.mp Altos.completas _ p) r c hs

theorem barreraRatón {n s q x H : Nat}
    (p : n%589824 ∈ QuinceMenos.pendientes)
    (r : iterar 16 n+1=2^s*q) (o : q%2=1)
    (c : x+1=3^s*q) (hs : 4*(H-peso H x)+17≤s)
    (b : sumaSalida H x<3^(peso H x+1)) :
    ∀ h, 0<h → h≤H → Falla n (16+s+h) := by
  have lo := pesoPendiente p
  have d : 2^12 ∣ iterar 16 n+1 := by
    rw [r]
    exact Nat.dvd_mul_right_of_dvd (Nat.pow_dvd_pow 2 (by omega : 12≤s)) _
  exact prefijos (by omega) (Altos.siete (List.all_eq_true.mp Altos.completas _ p) p d)
    r o c hs b

theorem barreraBloques {r s E : Nat} (p : r%589824 ∈ QuinceMenos.pendientes)
    (e : 0<E) (hs : 4*E+17≤s) (K : Nat) :
    ∃ n q b, K<n ∧ n%589824=r%589824 ∧ iterar 16 n+1=2^s*q ∧
    11*(3^s*q)+27=2^(4*E)*b ∧ ∀ h, 0<h → h≤4*E → Falla n (16+s+h) := by
  obtain ⟨n,q,b,l,g,x,c⟩ := buscarBloques r s E K
  have a : n%589824 ∈ QuinceMenos.pendientes := g.symm ▸ p
  exact ⟨n,q,b,l,g,x,c,fallaBloques a (List.all_eq_true.mp Altos.completas _ a) e hs x c⟩

#print axioms nivelesRatón
#print axioms barreraRatón
#print axioms barreraBloques
end RamaImpar
