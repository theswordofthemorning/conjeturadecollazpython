/- El tercer tramo puede terminar antes de la siguiente discrepancia. -/
import SumaDoble
namespace Camaleonas.Doble
open CadenaDeCortes Salidas TresUnos
variable {x y a b c B C : ℕ}

structure Lectura (a b c x y : ℕ) : Prop where
  primero : Corte a x y
  segundo : Corte b (salir a x) (salir a y)
  ultimo : desacuerdos c (salir b (salir a x)) (salir b (salir a y))=0
  distintos : salir b (salir a x)≠salir b (salir a y)

theorem Lectura.invertir (h : Lectura a b c x y) : Lectura a b c y x := by
  have hz := h.ultimo
  refine ⟨h.primero.invertir,h.segundo.invertir,?_,Ne.symm h.distintos⟩
  unfold desacuerdos at *
  omega

theorem tope {u : ℤ} (he : (x:ℤ)-y=2^a*u) (hx : x<2^B) (hy : y<2^B) (ha : a<B) :
    u.natAbs ≤ 2^(B-a) := by
  have hb : ((x:ℤ)-y).natAbs≤2^B := by omega
  rw [he,Int.natAbs_mul,Int.natAbs_pow] at hb
  apply Nat.le_of_mul_le_mul_left _ (by positivity : 0<2^a)
  rw [←pow_add,Nat.add_sub_of_le ha.le]
  exact hb

def Datos (a b c B C : ℕ) := ∃ p q : ℕ, ∃ w u e : ℤ,
  p≤a ∧ q≤b ∧ w.natAbs≤7*3^b ∧ u.natAbs≤2^(B-a) ∧ e.natAbs≤8*2^(C-b) ∧
  Cadena (terna w u e p q b) (b+c)

theorem Lectura.orientada (h : Lectura a b c x y) (ho : iterar a x%2=1)
    (hx : x<2^B) (hy : y<2^B) (hx' : salir a x<2^C) (hy' : salir a y<2^C)
    (hc : 2≤c) : Datos a b c B C := by
  have hh := h.primero.difieren
  have hi := h.segundo
  rw [salida,salida] at hi
  obtain ⟨w,hw,ht,hf⟩ := eliminar ho (by omega : iterar a y%2=0) hi
  obtain ⟨u,hu,h1,_⟩ := h.primero.cociente
  obtain ⟨v,hv,_,hodd⟩ := h.segundo.cociente
  have hb := tope hu hx hy (h.primero.longitud hx hy)
  have hd := tope hv hx' hy' (h.segundo.longitud hx' hy')
  let p := peso a x
  let q := peso b (salir a x)
  let f := (2:ℤ)^(b+2)*((salir b (salir a x):ℤ)-salir b (salir a y))
  have hn : f≠0 := mul_ne_zero (by positivity) (by have := h.distintos; omega)
  have hl : (2:ℤ)^(b+2+c)∣f := by
    rw [pow_add]
    exact mul_dvd_mul_left _ (divisible h.ultimo)
  dsimp only at hf
  rw [←salida,←salida,h1,hv,←mul_assoc _ _ u,←pow_add] at hf
  rcases hf with he|he
  · have hs : suma (terna w u (8*v) p q b)=f := by
      rw [evaluar]
      unfold f q p
      rw [he]
      ring
    refine ⟨p,q,w,u,8*v,PasoGiro.longitud_peso ..,PasoGiro.longitud_peso ..,ht,hb,?_,
      cadena hw hodd (Or.inl rfl) hc (hs.symm ▸ hn) (by rw [hs]; exact hl)⟩
    rw [Int.natAbs_mul]
    exact Nat.mul_le_mul_left 8 hd
  · have hs : suma (terna w u 0 p q b)= -f := by
      rw [evaluar,mul_zero,add_zero]
      exact he.symm
    refine ⟨p,q,w,u,0,PasoGiro.longitud_peso ..,PasoGiro.longitud_peso ..,ht,hb,by simp,
      cadena hw hodd (Or.inr rfl) hc (by rw [hs]; exact neg_ne_zero.mpr hn)
        (by rw [hs]; exact dvd_neg.mpr hl)⟩

theorem Lectura.datos (h : Lectura a b c x y) (hx : x<2^B) (hy : y<2^B)
    (hx' : salir a x<2^C) (hy' : salir a y<2^C) (hc : 2≤c) : Datos a b c B C := by
  by_cases ho : iterar a x%2=1
  · exact h.orientada ho hx hy hx' hy' hc
  have := h.primero.difieren
  exact h.invertir.orientada (by omega) hy hx hy' hx' hc

#print axioms Lectura.datos
end Camaleonas.Doble
