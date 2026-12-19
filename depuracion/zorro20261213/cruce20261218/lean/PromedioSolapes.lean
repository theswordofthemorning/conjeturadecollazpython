import UnionFases

/- Recuento exacto de las posiciones cubiertas en el interior. -/
namespace Baile.Solape
open Finset Salidas Auditoria TresPistas Fibras Fuse Fuse.Linear
open scoped Classical
noncomputable section
variable {a b c d e i j k m n r s t w x y B D : ℕ} {ε u v : ℝ} {f g : ℕ → ℝ}
open PuenteFases (F referencia)
variable {u v z h l : ℕ}

def cuota (d n : ℕ) := mediaB (n+d) (marca (toca d n))
def descuento (d i : ℕ) := mediaB (i+1+d) (marca (proxima d (i+1)))

theorem sumas (d n : ℕ) :
    cuota d (n+1) = cuota d n + tasa (copia d) d - ∑ i∈range n, descuento d i := by
  have hg : Local (n+d) (marca (toca d n)) :=
    fun l x => if_congr (toca_local d n _ (by intros;omega) l x) rfl rfl
  have ht : mediaB (n+1+d) (fun x => marca (toca d n) (T x)) = cuota d n := by
    rw [show n+1+d=1+(n+d) by omega]
    exact desplaza hg 1
  have hc : mediaB (n+1+d) (marca (copia d)) = tasa (copia d) d :=
    (locales d).sube (by omega)
  have hu : mediaB (n+1+d) (fun x => ∑ i∈range n, marca (proxima d (i+1)) x) =
      ∑ i∈range n, descuento d i := by
    rw [suma_media _ _ (fun i => marca (proxima d (i+1)))]
    exact sum_congr rfl (fun i hi => (proxima_local d (i+1)).sube (by simp at hi;omega))
  rw [←ht,←hc,←hu]
  unfold cuota mediaB
  simp only [balance,sum_sub_distrib,sum_add_distrib,sub_div,add_div]

def total (d n : ℕ) :=
  ∑ i∈range n, (((n:ℝ)-i)-1)*descuento d i

theorem cuota_total (d n : ℕ) :
    cuota d n = (n:ℝ)*tasa (copia d) d - total d n := by
  induction n with
  | zero =>
    simp [cuota,mediaB,marca,toca,total]
  | succ n ih =>
    have ht : total d (n+1)=total d n+∑ i∈range n, descuento d i := by
      unfold total
      rw [sum_range_succ,←sum_add_distrib]
      push_cast
      rw [show (n:ℝ)+1-n-1=0 by ring,zero_mul,add_zero]
      exact sum_congr rfl (fun i _ => by ring)
    rw [sumas,ih,ht]
    push_cast
    ring

theorem vecino (hd : 10≤d) : descuento d 0 = 15 / 2^(d+1) := by
  have he : proxima d 1=copia (d+1) :=
    funext (fun _ => propext (junta (by omega)))
  unfold descuento
  rw [show 0+1+d=d+1 by omega,he]
  exact exacta (by omega)

theorem nulo (hi : 1 ≤ i) (hd : i+1+6≤d) : descuento d i=0 := by
  have he (x : ℕ) : ¬proxima d (i+1) x :=
    fun h => (Nat.not_lt.mpr hd) (alejada (by omega) h)
  simp [descuento,mediaB,marca,he]

theorem corrige (hd : 10≤d) (hv : 1≤v) (hu : v≤5) :
    descuento d (d-1-v) = (#(cruces 0 v):ℝ)*2^v/2^(d+d) := by
  unfold descuento
  rw [cuenta (v:=v) hd (by omega) (by omega) (by omega)]
  conv_rhs =>
    rw [show d+d=d-1-v+1+d+v by omega,pow_add _ _ v]
  field_simp

#print axioms sumas
#print axioms cuota_total
#print axioms vecino
#print axioms nulo
#print axioms corrige
end
end Baile.Solape
