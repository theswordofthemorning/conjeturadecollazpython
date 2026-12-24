import CodexBAvocetasDesdeSetentaYDos

/- Codex B · R811 · Avocetas. Toda columna con dos citas tiene una única fecha de origen. Es la fecha inicial más tardía desde la que aún se pueden reunir los cuatro. -/
namespace CodexBAvocetasUnOrigenPorColumna
open Salidas (iterar T)
open Reinicios (peso)
open CodexBAvocetasFilaDeUves (N V)
open CodexBAvocetasElPesoDeLasDosParejas (ancho)
open CodexBAvocetasVentanaSobreLaFila (Destino)
open CodexBAvocetasLosTresOrigenes (Origen Tres)
open CodexBAvocetasLaClasificacionYUnaCuarta (Empareja Cuarta)
open CodexBAvocetasLaCuartaEnSetenta (X)
attribute [local irreducible] Salidas.T Salidas.iterar Reinicios.peso

open CodexBAvocetasElPesoDeLasDosParejas (siguiente)
open CodexBAvocetasLosTresOrigenes (unidad)
open CodexBAvocetasLaPreguntaPorUnCuartoOrigen (sube)
open CodexBAvocetasLaClasificacionYUnaCuarta (inicio equiv)
open Finset

def activa (d i j : ℕ) := Destino (d+1-j) (peso j (V i)) (iterar j (V i))
def ultima (d i j : ℕ) := j≤d+1 ∧ Origen (d+1-j) (peso j (V i)) (iterar j (V i))

variable {d i u j : ℕ}

theorem cumple (l : i<2^d) (b : j≤d+1) :
    iterar j (V i)%3≠0 ∧ 0 < iterar j (V i) ∧
    iterar j (V i)<ancho (d+1-j) (peso j (V i)) := by
  induction j with
  | zero => simpa only [iterar,peso,tsub_zero] using inicio l
  | succ j ih =>
    obtain ⟨a,c,v⟩ := ih (by omega)
    rw [show d+1-j=d+1-(j+1)+1 by omega] at v
    rw [Salidas.sumar,Cota.sumaPeso]
    simp only [iterar,peso,add_zero]
    exact ⟨unidad a,siguiente c v⟩

theorem siguiente_fecha (_h : j<d+1) :
    activa d i (j+1) ↔
    Destino (d+1-j-1) (peso j (V i)+iterar j (V i)%2) (T (iterar j (V i))) := by
  rw [activa,Salidas.sumar,Cota.sumaPeso,show d+1-(j+1)=d+1-j-1 by omega]
  simp only [iterar,peso,add_zero]

theorem retrocede (l : i<2^d) (b : j≤d+1) (f : activa d i j) (z : u≤j) :
    activa d i u := by
  induction j with
  | zero => rwa [show u=0 by omega]
  | succ j ih =>
    rcases Nat.eq_or_lt_of_le z with rfl|a
    · exact f
    obtain ⟨e,h,g⟩ := cumple l (show j≤d+1 by omega)
    have m : d+1-j=d+1-(j+1)+1 := by omega
    rw [m] at g
    apply ih (by omega) _ (by omega)
    rw [activa,m]
    rw [siguiente_fecha (by omega),show d+1-j-1=d+1-(j+1) by omega] at f
    exact sube e h g f

theorem termina : ultima d i j ↔
    j≤d+1 ∧ activa d i j ∧ (j<d+1 → ¬activa d i (j+1)) := by
  rw [ultima,Origen]
  constructor
  · rintro ⟨b,h,g⟩
    refine ⟨b,h,fun r=>?_⟩
    rw [siguiente_fecha r]
    exact g.resolve_left (by omega)
  rintro ⟨b,h,g⟩
  refine ⟨b,h,?_⟩
  rcases Nat.eq_or_lt_of_le b with t|t
  · exact Or.inl (by omega)
  exact Or.inr (fun f=>g t ((siguiente_fecha t).mpr f))

theorem hasta (l : i<2^d) (h : ultima d i j) (g : ultima d i u) : u≤j := by
  by_contra! t
  exact (termina.mp h).2.2 (by have := g.1;omega)
    (retrocede l g.1 (termina.mp g).2.1 t)

theorem unica (l : i<2^d) (h : ultima d i j) (g : ultima d i u) : j=u :=
  le_antisymm (hasta l g h) (hasta l h g)

theorem criterio (l : i<2^d) : Empareja d i ↔ ∃ j, ultima d i j := by
  have z : Empareja d i ↔ activa d i 0 := by
    simpa only [activa,peso,iterar,tsub_zero] using equiv l
  classical
  constructor
  · intro e
    let S := (range (d+2)).filter (activa d i)
    have f : S.Nonempty := ⟨0,mem_filter.mpr ⟨mem_range.mpr (by omega),z.mp e⟩⟩
    obtain ⟨b,t⟩ := mem_filter.mp (S.max'_mem f)
    have a := mem_range.mp b
    refine ⟨S.max' f,termina.mpr ⟨by omega,t,fun r g=>?_⟩⟩
    have k := S.le_max' (S.max' f+1) (mem_filter.mpr ⟨mem_range.mpr (by omega),g⟩)
    omega
  rintro ⟨j,h⟩
  exact z.mpr (retrocede l h.1 (termina.mp h).2.1 (Nat.zero_le _))

end CodexBAvocetasUnOrigenPorColumna
#print axioms CodexBAvocetasUnOrigenPorColumna.cumple
#print axioms CodexBAvocetasUnOrigenPorColumna.siguiente_fecha
#print axioms CodexBAvocetasUnOrigenPorColumna.retrocede
#print axioms CodexBAvocetasUnOrigenPorColumna.termina
#print axioms CodexBAvocetasUnOrigenPorColumna.hasta
#print axioms CodexBAvocetasUnOrigenPorColumna.unica
#print axioms CodexBAvocetasUnOrigenPorColumna.criterio
