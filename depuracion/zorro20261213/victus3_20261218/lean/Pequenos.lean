import Precio

namespace Precio
open Salidas Reinicios IdentidadBase QuinceMenos

def chequeo (t : Nat) := (List.range 71).any fun j => decide (iterar j (n t) < n t)

set_option maxHeartbeats 5000000 in
theorem tabla : (List.range 114).all chequeo = true := by decide +kernel

theorem pequenos {t : Nat} (ht : t < 114) : Baja (n t) := by
  have v := List.all_eq_true.mp tabla t (List.mem_range.mpr ht)
  obtain ⟨j,_,hj⟩ := List.any_eq_true.mp v
  have p : 0 < n t := by unfold n; omega
  exact ⟨iterar j (n t),positivo p,of_decide_eq_true hj,adelante _ _⟩

theorem piloto {t m j k : Nat} (hm : 0<m) (hj : j≤8192) (hk : k≤8192)
    (e : iterar j (n t)=iterar k m)
    (r : 3^peso j (n t)*2^k < 3^peso k m*2^j) : Baja (n t) := by
  by_cases h : t<114
  · exact pequenos h
  · exact baja (by unfold n; omega) hm hj hk e r

#print axioms tabla
#print axioms piloto
end Precio
