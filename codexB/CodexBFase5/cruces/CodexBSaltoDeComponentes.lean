import CodexBTransicionEnElNumeroDeGrupos

/- Codex B · En las ventanas completas de W, el número de
   componentes con algún miembro menor que N pasa exactamente
   de crecimiento lineal a sublineal al pasar de 44 a 45. -/
namespace CodexBSaltoDeComponentes
open CodexBRedConRelevos (Regla grupo compara)
open CodexBMinimoDeDieciocho (exacta)
open CodexBComponentesYCoste (C exactas)
open CodexBTransicionEnElNumeroDeGrupos (separa lineal sublineal inferior poco distinto)
open CodexBHendidura44 (rama viaja)
open CodexBEncuentroDieciseis (viajero)
open CodexBArranque (P)
attribute [local irreducible] QuinceMenos.pendientes
variable {D k N x y : ℕ}

def red (D : ℕ) : Regla := fun _ i=>i≤D
def a := 1889806600921947
def b := 2^60*3^31

theorem misma (D : ℕ) : grupo (red D)=CodexBRedDePlazo.grupo D := by
  have f : compara (red D)=CodexBRedDePlazo.toca D := by
    funext u v
    apply propext
    constructor
    · rintro ⟨p,q,i,j,l,g,t⟩
      exact ⟨p,q,i,l,j,g,t⟩
    rintro ⟨p,q,i,l,j,g,t⟩
    exact ⟨p,q,i,j,l,g,t⟩
  rw [grupo,f]
  rfl

theorem completa : exacta (red D) ↔ 45≤D := by
  rw [exacta,misma]
  exact CodexBUmbralExacto.umbral

theorem fila (l : D≤44) : separa (red D) a b := by
  have e (i : ℕ) : a+b*i=rama i := by unfold a b rama P;ring
  refine ⟨by unfold b;positivity,fun i=>by rw [e];exact viaja i,fun i j h=>?_⟩
  rw [misma,e,e] at h
  exact (CodexBHendidura44.separa l).mp h

theorem inferior44 (l : D≤44) (h : a<N) : N<(a+b+1)*C (red D) N :=
  inferior (fila l) h

theorem superior45 (l : 45≤D) (h : 2^(26*k)≤N) : C (red D) N*2^k≤13*N :=
  exactas (completa.mpr l) h

theorem umbral :
    (lineal (red D) ↔ D≤44) ∧ (sublineal (red D) ↔ 45≤D) := by
  have u : 45≤D → sublineal (red D) := fun l=>poco (completa.mpr l)
  have h : D≤44 → lineal (red D) := fun l=>⟨_,a+1,fun _ g=>inferior44 l g⟩
  exact ⟨⟨fun g=>by by_contra! f;exact distinto (u (by omega)) g,h⟩,
    ⟨fun g=>by by_contra! f;exact distinto g (h (by omega)),u⟩⟩

end CodexBSaltoDeComponentes
#print axioms CodexBSaltoDeComponentes.inferior44
#print axioms CodexBSaltoDeComponentes.superior45
#print axioms CodexBSaltoDeComponentes.umbral
