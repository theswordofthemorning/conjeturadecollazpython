import CodexBTodasLasMarcasEnUnaClase

/- Codex B · R262. La cota inferior no necesita mezclar
   clases. Incluso al elegir una sola y los viajes que la
   alcanzan desde una subfamilia, se conserva el mínimo. -/
namespace CodexBMismoPrecioEnCadaSubfamilia
open CodexBTodasLasUniones (Sitio)
open CodexBCincoLetras (lee)
open CodexBOchoFilas (U)
open CodexBPalabrasDeCincoLetras (mantiene)
open CodexBGruposDeCodigo (Regla Densa)
open CodexBCincoConCualquierDemoraFija (en_muestra)
open CodexBAlfabetoOptimoPorBloque (Mismas emite suficiente igual)
open CodexBElPrecioDeLosRelojes (basta par empalma paso)
open CodexBTodasLasMarcasEnUnaClase (Zona llena dos)
attribute [local irreducible] Salidas.T Salidas.iterar Reinicios.peso QuinceMenos.pendientes
variable {α : Type} {F : ℕ → Prop} {a b q d M z : ℕ} {g : ℕ → Fin q}
set_option maxHeartbeats 1450000

def Lee (F : ℕ → Prop) (f : ℕ → α) (b : ℕ) (g : ℕ → Fin q) (a d : ℕ) :=
  ∀ ⦃x y⦄, Sitio x → Sitio y → F x → F y → Mismas b g x y d →
    ∀ i<b, f (U^[i] (U^[a] x))=f (U^[i] (U^[a] y))

def Hay (F : ℕ → Prop) (f : ℕ → α) (b q : ℕ) :=
  ∃ (g : ℕ → Fin q) (a d : ℕ), Lee F f b g a d

theorem costo (c : Densa F) (l : 0<b) (h : Lee F lee b g a d) : 4^b+1≤q := by
  by_contra! t
  let e : Regla b := fun x=>⟨(g x).val,(g x).isLt.trans_le (by omega)⟩
  obtain ⟨x,y,p,s,v,w,u,i,j,k⟩ := en_muestra c l e a d
  have f : Mismas b g x y d :=
    fun r z=>Fin.ext (congrArg (@Fin.val (4^b)) (igual e u r z))
  exact k (h p s v w f i j)

theorem letras (c : Densa F) (l : 0<b) : Hay F lee b q ↔ 4^b+1≤q := by
  refine ⟨fun ⟨_,_,_,h⟩=>costo c l h,fun h=>⟨emite h,0,2,?_⟩⟩
  intro x y p r _ _ t
  exact (suficiente h p r t).1

theorem conoce (l : 0<b) (h : Lee F par b g a d) :
    Lee (fun x=>F x ∧ F (U^[b] x)) lee b g (a+1) (d+1) := by
  intro x y p r v w t i j
  have u := h p r v.1 w.1 (fun s z=>t s (by omega : s<d+1))
  have f := h (mantiene p b) (mantiene r b) v.2 w.2 (paso t) 0 l
  exact empalma p r u f i j

theorem relojes (c : Densa F) (l : 0<b) : Hay F par b q ↔ 4^b+1≤q := by
  refine ⟨fun ⟨_,_,_,h⟩=>costo (dos c b) l (conoce l h),fun h=>⟨emite h,0,2,?_⟩⟩
  intro x y p r _ _ t
  exact basta h p r t

theorem cualquiera (m : 0<M) (s : 0<z) (l : 0<b) (r H q : ℕ) :
    (Hay (Zona r M H z) lee b q ↔ 4^b+1≤q) ∧
    (Hay (Zona r M H z) par b q ↔ 4^b+1≤q) :=
  ⟨letras (llena m s r H) l,relojes (llena m s r H) l⟩

theorem llega_al_uno (l : 0<b) (r t i j H q : ℕ) :
    Hay (Zona (r+589824*t) (589824*2^i*3^j) H 1) par b q ↔ 4^b+1≤q :=
  relojes (llena (by positivity) (by decide) _ _) l

end CodexBMismoPrecioEnCadaSubfamilia
#print axioms CodexBMismoPrecioEnCadaSubfamilia.costo
#print axioms CodexBMismoPrecioEnCadaSubfamilia.letras
#print axioms CodexBMismoPrecioEnCadaSubfamilia.conoce
#print axioms CodexBMismoPrecioEnCadaSubfamilia.relojes
#print axioms CodexBMismoPrecioEnCadaSubfamilia.cualquiera
#print axioms CodexBMismoPrecioEnCadaSubfamilia.llega_al_uno

