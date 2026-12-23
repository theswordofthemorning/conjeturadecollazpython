import CodexBCimaSube

/- Codex B · La decisión en una fusión compara exactamente las dos
   entradas de menor precio de los árboles finitos del centro. -/
namespace CodexBRetiradoPrecio
open Salidas Reinicios CodexBPrimerExceso CodexBRamasPrecio CodexBUmbralArbol
open CodexBTraslado CodexBLecturaCima CodexBPrimerRecord CodexBCimaBaja
open CodexBCimaSube CodexBArbolCima CodexBPrecioTecho
variable {b c k K i j x y t : ℕ}

theorem une (l : Llega b i x) (r : Siguiente b k c) :
    Llega c (i+k) x := by
  have u := r.alta
  have d := original r.entrada
  refine ⟨by rw [sumar,l.1,r.e],?_⟩
  intro j h
  rcases lt_or_ge j i with a|a
  · exact (l.2 j a).trans u.le
  obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le a
  rw [sumar,l.1]
  exact d.2 m (by omega)

theorem misma (l : Llega b i x) (k K t : ℕ) :
    F K (2^k*t) i x=F (J b k K) t (i+k) x := by
  unfold F J CodexBTraslado.paso
  rw [Cota.sumaPeso,l.1,Nat.add_sub_add_right,pow_add 2]
  ring

theorem pierde (s : Siguiente b k c) (l : Izquierda b i x) (r : Derecha b k c j y)
    (h : c<K) (v : c<t) (g : larga (b+1) k≤t) :
    SaleDeLista (altura b K k t)
      (@ite ℕ (Mejora x (i+k) y j) (Classical.propDecidable _)
        (F K (2^k*t) i x) (F (J b k K) t j y)) := by
  classical
  have w := s.corte h v
  have z := original l.1.1
  have p := cabeza l (s.alta.trans h) g
  have q := w.lider r
  have a := s.salida g K
  have o := fusion p q (CodexBPrimerExceso.mayor a) a
  rw [misma z] at o ⊢
  have d := w.g.orden (une z s) (original r.1.1)
  by_cases e : Mejora x (i+k) y j
  · simpa only [ite_eq_left e,ite_eq_left (d.mpr e)] using o
  simpa only [ite_eq_right e,ite_eq_right (mt d.mp e)] using o

theorem por_precio (s : Siguiente b k c) (l : Izquierda b i x)
    (r : Derecha b k c j y) :
    Lee b (@ite ℕ (Mejora x (i+k) y j) (Classical.propDecidable _) x y) := by
  classical
  let K := c+1
  let M := c+1+larga (b+1) k
  have g : 0<M := by unfold M;omega
  have z (t : ℕ) (p : 0<t) := pierde s l r (by omega : c<K)
    (lt_of_lt_of_le (show c<M by unfold M;omega) (Nat.le_mul_of_pos_right M p))
    (le_trans (show larga (b+1) k≤M by unfold M;omega) (Nat.le_mul_of_pos_right M p))
  refine ⟨3^K*2^k*M,
    if Mejora x (i+k) y j then paso K i x*2^k*M else paso (J b k K) j y*M,by positivity,?_⟩
  intro t p
  have m := z t p
  by_cases e : Mejora x (i+k) y j
  · simpa only [ite_eq_left e,altura,F,mul_assoc] using m
  simpa only [ite_eq_right e,altura,F,mul_assoc] using m

end CodexBRetiradoPrecio

#print axioms CodexBRetiradoPrecio.une
#print axioms CodexBRetiradoPrecio.misma
#print axioms CodexBRetiradoPrecio.pierde
#print axioms CodexBRetiradoPrecio.por_precio
