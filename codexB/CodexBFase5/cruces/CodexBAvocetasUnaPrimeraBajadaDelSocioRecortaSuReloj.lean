import CodexBAvocetasCopiasDeTodoElPlanoDesdeUnRectangulo

/- Codex B · R2104 · Avocetas. Un récord de primera bajada para el
intervalo de los socios recorta su reloj aun si la cita original
tiene longitud arbitraria. La hipótesis se mantiene visible. -/
namespace CodexBAvocetasUnaPrimeraBajadaDelSocioRecortaSuReloj
open Salidas (iterar sumar)
open CodexBAvocetasElRegresoDesdeElUnoTambienSeDeshace (nulo ciclo)
open CodexBAvocetasTodasLasEsquinasPasanPorUnSoloDestino (Alto)
open CodexBAvocetasLasEsquinasDeLosDosPlazos (Dentro Esquina por_esquinas)

def Record (x R : ℕ) :=
  ∀y<x,1<y → ∃i≤R,iterar i y<y

variable {x J R d k : ℕ}

theorem corta (g : Record x R) (p : 2<x) (a : Alto x J)
    (l : d≤J) (h : Esquina x d k) : k<R := by
  obtain ⟨y,b,e⟩ := h.1
  have z : 2 < iterar k y := e.symm ▸ p.trans_le (a d l)
  have u : 1<y := by
    by_contra! r
    interval_cases y
    · rw [nulo] at z
      omega
    rcases ciclo k with v|v <;> omega
  obtain ⟨i,t,c⟩ := g y b u
  have f : i≠0 := by
    rintro rfl
    exact (lt_irrefl _ c)
  by_contra! r
  have w := (h.2 d le_rfl (k-i) (by omega)
    ⟨iterar i y,c.trans b,by rw [←sumar,Nat.add_sub_of_le (t.trans r),e]⟩).2
  omega

theorem reloj (g : Record x (R+1)) (p : 2<x) (a : Alto x J) :
    (∃k,Dentro x J k) ↔ Dentro x J R := by
  refine ⟨?_,fun h=>⟨R,h⟩⟩
  rintro ⟨k,v⟩
  obtain ⟨d,l,i,_,f⟩ := (por_esquinas ..).mp v
  exact ⟨d,l,i,Nat.le_of_lt_succ (corta g p a l f),f.1⟩

theorem setecientos (g : Record x 722) (p : 2<x) (a : Alto x J)
    (h : ¬Dentro x J 721) : ∀k,¬Dentro x J k :=
  fun k z=>h ((reloj g p a).mp ⟨k,z⟩)

end CodexBAvocetasUnaPrimeraBajadaDelSocioRecortaSuReloj
#print axioms CodexBAvocetasUnaPrimeraBajadaDelSocioRecortaSuReloj.corta
#print axioms CodexBAvocetasUnaPrimeraBajadaDelSocioRecortaSuReloj.reloj
#print axioms CodexBAvocetasUnaPrimeraBajadaDelSocioRecortaSuReloj.setecientos
