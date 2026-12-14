/- En una lectura de menos de R discrepancias, basta aplicar la
   estimación aritmética en las dimensiones 1,...,R. -/
import CadenaMovil
namespace Camaleonas.Movil
open Salidas TresUnos CadenaDeCortes
variable {d n x b w R K : ℕ} {E : ℤ}

def ancho (d R : ℕ) := 3+2*d*(R+1)
def margen (d R K : ℕ) := K.log2+1+ancho d R*R

theorem de_precio (hr : 0<R)
    (h : 2^((8*R-4*R)*n) ≤ K^R*(2^w)^(8*R)) :
    n ≤ K.log2+1+2*w := by
  have ht := h.trans (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left
    (Nat.lt_log2_self.le : K≤2^(K.log2+1)) R))
  rw [←pow_mul,←pow_mul,←pow_add] at ht
  have hl := (Nat.pow_le_pow_iff_right (by decide : 1<2)).mp ht
  have hv : R*(4*n)≤R*(K.log2+1+8*w) := by
    rw [show 8*R-4*R=4*R by omega] at hl
    convert hl using 1 <;> ring
  have := Nat.le_of_mul_le_mul_left hv hr
  omega

theorem por_grupo (he : Estimacion R (8*R) K) (hr : 0<R)
    {xs : List Termino} (hc : Cadena xs n) (hl : xs.length≤R)
    (ht : ∀ z ∈ xs, z.t≤n ∧ z.q≤n) (hp : precio xs≤2^w) :
    n ≤ K.log2+1+2*w := by
  apply de_precio hr
  exact (precio_total he (by omega) hc hl ht).trans
    (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hp _))

theorem ancho_error (hu : E.natAbs≤(3^d)^R) : 6*(E.natAbs*3^d)≤2^ancho d R := by
  have hi := Nat.mul_le_mul_left 6 (Nat.mul_le_mul_right (3^d) hu)
  rw [←pow_succ,←pow_mul] at hi
  apply hi.trans
  rw [ancho,pow_add,mul_assoc, pow_mul 2 2]
  exact Nat.mul_le_mul (by decide) (Nat.pow_le_pow_left (by decide) _)

theorem inicial (he : E≠0) (hm : divisor d x ∣ E) (hb : x<2^b)
    (hu : 6*(E.natAbs*3^d)≤2^ancho d R) (q : ℕ) :
    precio [⟨0,q,normal E d x⟩] ≤ 2^b*2^ancho d R := by
  have ha : E.natAbs*3^d ≤ 2^ancho d R := by omega
  have hd : E.natAbs≤E.natAbs*3^d := Nat.le_mul_of_pos_right _ (by positivity)
  have ht := (Int.natAbs_add_le (normal E d x-E*x) (E*x)).trans
    (Nat.add_le_add_right (normal_cerca he hm) _)
  rw [sub_add_cancel,Int.natAbs_mul E,Int.natAbs_natCast] at ht
  have hz := Nat.mul_le_mul_left x (hd.trans ha)
  rw [Nat.mul_comm E.natAbs x] at ht
  simp only [precio,List.map_cons,List.map_nil,List.prod_cons,List.prod_nil,mul_one,factor]
  refine max_le (Nat.succ_le_of_lt (by positivity)) ?_
  have hc := Nat.mul_le_mul_right (2^ancho d R) (show x+1≤2^b by omega)
  rw [add_mul,one_mul] at hc
  omega

theorem grupo (he : Estimacion R (8*R) K) (hd : 0<d) (hb : x<2^b)
    (hn : iterar n x≠iterar n (iterar d x)) (hs : distancia d n x<R) :
    n<2*(b+margen d R K) := by
  obtain ⟨E,hE,hm,hu⟩ := comun hd n x
  have hm' : divisor d x ∣ E := hm 0 (by omega)
  have ha := ancho_error (hu.trans (Nat.pow_le_pow_right (by positivity)
    (show distancia d n x+1≤R by omega)))
  have hx : x≠iterar d x := fun h => hn (congrArg (iterar n) h)
  obtain ⟨ys,hc,ht,hl,hp⟩ := recorrer hE hm hn ha (by positivity)
    (empezar (peso n x) (normal_ne hE hm' hx))
  simp only [List.length_singleton,zero_add] at hc ht hl
  have hi := hp.trans (Nat.mul_le_mul_right _ (inicial hE hm' hb ha _))
  rw [mul_assoc,←pow_succ',←pow_mul,←pow_add] at hi
  have hw : precio ys ≤ 2^(b+ancho d R*R) :=
    hi.trans (Nat.pow_le_pow_right (by decide)
      (Nat.add_le_add_left (Nat.mul_le_mul_left _ (by omega)) _))
  have := por_grupo he (by omega) hc (by omega) ht hw
  unfold margen
  omega

#print axioms por_grupo
#print axioms grupo
end Camaleonas.Movil
