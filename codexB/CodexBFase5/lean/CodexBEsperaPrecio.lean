import CodexBPrecioSexto

/- Codex B · Si la pendiente no superó C y no hubo repetición,
   la cantidad de sitios distintos se controla por una sexta potencia. -/
namespace CodexBEsperaPrecio
open Salidas Reinicios Finset CodexBImparesDistintos CodexBPrecioSexto
open CodexBArbolCima CodexBPesoArbol
variable {x n j i b C r : ℕ}

def SinRepetir (x n : ℕ) := ∀ i≤n, ∀ j< i, iterar j x≠iterar i x
def Bajo (x C n : ℕ) := ∀ j≤n, 3^peso j x≤2^j*C

theorem largo (p : 0<x) (s : SinRepetir x n) (h : Bajo x C n) :
    (n+1)^6≤(1+12*n)*(C*x)^6 := by
  obtain ⟨i,l,q⟩ := exists_max_image (range (n+1)) (fun k=>iterar k x) (by simp)
  have u : i≤n := Nat.le_of_lt_succ (mem_range.mp l)
  have f := card_le_card_of_injOn (s:=range (n+1)) (t:=Icc 1 (iterar i x))
    (fun k=>iterar k x) (fun k a=>mem_Icc.mpr ⟨BasesPadres.positivo k x p,q k a⟩)
    (by
      intro k a t v e
      have y := mem_range.mp a
      have z := mem_range.mp v
      rcases lt_trichotomy k t with w|w|w
      · exact (s t (by omega) k w e).elim
      · exact w
      exact (s k (by omega) t w e.symm).elim)
  have a : n+1≤ iterar i x := by simpa using f
  have d : Distintos x i := fun j v k w _=>s j (by omega) k w
  exact (Nat.pow_le_pow_left a 6).trans ((bajo p d (h i u)).trans
    (Nat.mul_le_mul_right _ (Nat.add_le_add_left (Nat.mul_le_mul_left _
      ((Cota.tope i x).trans u)) 1)))

theorem corte (a : 0<C*x) (v : C*x≤r^5) :
    (1+12*(2*(C*x)*r))*(C*x)^6 < (2*(C*x)*r+1)^6 := by
  let y := C*x
  let k := 2*y*r
  have m : 0<r := by by_contra! f;rw [show r=0 by omega] at v;exact (not_lt_of_ge v) (by simpa using a)
  have z : 0<k := Nat.mul_pos (Nat.mul_pos (by decide) a) m
  have d : 32*y^6≤k^5 := calc
    _ = 32*y^5*y := by ring
    _ ≤ 32*y^5*r^5 := Nat.mul_le_mul_left _ v
    _ = _ := by unfold k;ring
  change (1+12*k)*y^6<(k+1)^6
  calc
    _ < (32*k)*y^6 := Nat.mul_lt_mul_of_pos_right (by omega) (Nat.pow_pos a)
    _ = k*(32*y^6) := by ring
    _ ≤ k*k^5 := Nat.mul_le_mul_left _ d
    _ = k^6 := by ring
    _ < _ := Nat.pow_lt_pow_left (by omega) (by decide)

theorem repite (p : 0<x) (q : 0<C) (v : C*x≤r^5)
    (h : Bajo x C (2*(C*x)*r)) :
    ∃ i≤2*(C*x)*r, ∃ j< i, iterar j x=iterar i x := by
  by_contra! e
  exact (corte (Nat.mul_pos q p) v).not_ge (largo p e h)

theorem distintos (f : Llega b i x) : SinRepetir x i := by
  intro a l c g d
  have r : Llega b (i-c) (iterar c x) := cola (by rwa [Nat.add_sub_of_le (by omega : c≤ i)])
  have w : Llega b (i-a) (iterar a x) := cola (by rwa [Nat.add_sub_of_le l])
  rw [d] at r
  have := una r w
  omega

end CodexBEsperaPrecio

#print axioms CodexBEsperaPrecio.largo
#print axioms CodexBEsperaPrecio.corte
#print axioms CodexBEsperaPrecio.repite
#print axioms CodexBEsperaPrecio.distintos
