import CodexBAvocetasVentanaSobreLaFila

/- Codex B · R780 · Avocetas. Todas las excepciones de cualquier ventana fija, con las tres formas de emparejar, son exactamente las inserciones de una lista finita calculable. -/
namespace CodexBAvocetasSemillasParaLosCuatroPrefijos
open Salidas (iterar)
open Reinicios (peso)
open CodexBAvocetasCuentaDeUnaFibra (base)
open CodexBAvocetasVentanaSobreLaFila
open CodexBAvocetasLasOperacionesDelCatalogo (aplica todas)
open CodexBAvocetasTodoVieneDeUnaSemilla (genera)
open CodexBAvocetasApareceUnTramoRecortable (limite)
attribute [local irreducible] Salidas.T Salidas.iterar Reinicios.peso

def corte (K : ℕ) := limite (2*K+9)
def Semilla (K k b : ℕ) := k<corte K ∧ Ventana K k b
variable {K k b j i : ℕ}

theorem copia (K : ℕ) {a : List ℕ} (e : aplica a k b=(j,i)) :
    Ventana K j i ↔ Ventana K k b := by
  have z := (todas a k b (peso k (base b)) (iterar k (base b))).mpr ⟨rfl,rfl⟩
  rw [e] at z
  obtain ⟨x,w⟩ : CodexBTrazo.Trazo j (peso k (base b)) (base i) (iterar k (base b)) := z
  rw [equivalente,equivalente,x,w]

theorem finita (K j i : ℕ) : Ventana K j i ↔
    ∃ k b, Semilla K k b ∧ ∃ a : List ℕ, a.length≤j ∧ aplica a k b=(j,i) := by
  constructor
  · intro h
    obtain ⟨k,t,b,_,a,s,e⟩ := genera (y:=iterar j (base i)) ⟨rfl,rfl⟩ (acotado h)
    exact ⟨k,b,⟨t,(copia K e).mp h⟩,a,s,e⟩
  rintro ⟨k,b,h,a,_,e⟩
  exact (copia K e).mpr h.2

theorem ancho_de_la_lista (K : ℕ) : corte K=3^(2*K+11)-3 := by
  unfold corte limite
  rw [←pow_succ']

end CodexBAvocetasSemillasParaLosCuatroPrefijos
#print axioms CodexBAvocetasSemillasParaLosCuatroPrefijos.copia
#print axioms CodexBAvocetasSemillasParaLosCuatroPrefijos.finita
#print axioms CodexBAvocetasSemillasParaLosCuatroPrefijos.ancho_de_la_lista
