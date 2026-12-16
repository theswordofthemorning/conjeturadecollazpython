/- Dos enlaces interiores se componen sin cambiar las unidades de peso. -/
import EnlaceInterior
import CuatroEnlace
namespace SumarEnlace
open Salidas TresUnos FranjaEnlace EnlaceInterior

theorem suma {k m t a b c e f g i j N : Nat} (x : Lado k a e)
    (y : Lado m b f) (z : Lado t c g) (n : 1048576≤N) (l : N≤t)
    (h : t<m) (v : m<k) (u : k<2*N) (p : iterar i a=b) (q : iterar j b=c)
    (w : i+j≤400) :
    ∃ r s, 2^i<2*3^r ∧ 3^r<2^i ∧ 2^j<2*3^s ∧ 3^s<2^j ∧
      2^(i+j)<2*3^(r+s) ∧ 3^(r+s)<2^(i+j) := by
  obtain ⟨r,A,R,S⟩ := rigido x y n (by omega) v u p (by omega)
  obtain ⟨s,B,U,V⟩ := rigido y z n l h (by omega) q (by omega)
  have e' : iterar (i+j) a=c := by rw [sumar,p,q]
  obtain ⟨d,C,P,Q⟩ := rigido x z n l (by omega) u e' w
  rw [EntradaDirecta.sumarPeso,p] at C
  rw [show d=r+s by omega] at P Q
  exact ⟨r,s,R,S,U,V,P,Q⟩

theorem imposible {k m t a b c e f g N : Nat} (x : Lado k a e)
    (y : Lado m b f) (z : Lado t c g) (n : 1048576≤N) (l : N≤t)
    (h : t<m) (v : m<k) (u : k<2*N) (p : iterar 31 a=b) (q : iterar 31 b=c) :
    False := by
  obtain ⟨r,s,R,S,U,V,P,_⟩ := suma x y z n l h v u p q (by decide)
  have l1 := unico R S (r:=r) (s:=19) (by decide) (by decide)
  have l2 := unico U V (r:=s) (s:=19) (by decide) (by decide)
  subst r s
  exact (by decide : ¬ 2^(31+31)<2*3^(19+19)) P

theorem veintinueve {k m a b e f j H N : Nat} (x : Lado k a e) (y : Lado m b f)
    (n : 1048576≤N) (l : N≤m) (s : m<k) (g : k<2*N) (h : iterar j a=b)
    (u : 24≤H) (v : ¬HuellaPrefijo.Apoyada k H a) : 29≤j := by
  have w : PuertosHuella.Puerto k (iterar j a) := by
    rw [h]
    apply PuertosHuella.equivale.mpr
    exact ⟨m,s,by unfold Lado at y; unfold RaicesGrafo.Lado; omega⟩
  have d := (CuatroEnlace.borde v w).1
  by_cases h0 : j=28
  · subst j
    obtain ⟨r,_,R,S⟩ := rigido x y n l s g h (by decide)
    by_cases z : r≤17
    · have := Nat.pow_le_pow_right (by decide : 0<3) z
      omega
    have := Nat.pow_le_pow_right (by decide : 0<3) (show 18≤r by omega)
    omega
  omega

#print axioms veintinueve
#print axioms suma
#print axioms imposible
end SumarEnlace
