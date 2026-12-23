import CodexBInclusionPeriodica

/- Codex B · Una competencia en la primera V puede descartar
   al emisor aunque la V sea terminal. Esa señal distingue dos
   patrones de emisores de los que sólo pierden por un camino. -/
namespace CodexBDosEspeciales
open Salidas (iterar T)
open Reinicios CodexBArranque CodexBPatronPropio CodexBRedDeOmar
open CodexBSeparaLosTrece CodexBInclusionPeriodica CodexBTextoDeUves
open CodexBCuatroDescartes CodexBSeisSalidas CodexBDosExcepciones CodexBNudoCorto
open CodexBCopiaDelCamino (Par esta lleva inverso)
open CodexBNudoDeV (En dentro origen)
open CodexBRutaAbierta (Ruta anterior abre una une)
open CodexBExtremosDeRama (Inicio inicial)
open CodexBProyeccionBinaria (Juntos)
variable {r s t u x y z i j d : ℕ}

theorem corto (h : Cita r s 14 x z) (e : iterar 16 z%4=0) : ¬Camino x := by
  rintro ⟨w,L,p,_,_,t,b,v,_,_,g,_⟩
  have k : Ruta x z 1 := una (d:=.una _ _) h
  have l : Ruta w b 2 := una (d:=.dos _ _) g
  have a := anterior k (une (abre p) l) (by omega)
  have := CodexBDetenidaPorCuatro.termina e a
  omega

def Caso (r : ℕ) := ∃ i, Abierto (P r i) ∧ ¬Camino (P r i)

theorem caso (p : Nudo t s y z) (h : Cita r s 14 x z) (e : iterar 16 z%4=0)
    (g : Inicio x) : Caso r := by
  refine ⟨x/589824,?_⟩
  rw [←origen h.1]
  exact ⟨⟨inicial g,aplica (.inr (.inl ⟨y,z,t,r,s,p,h⟩))⟩,corto h e⟩

set_option maxHeartbeats 130000000
set_option maxRecDepth 60000
set_option Elab.async false

local macro "muestra" t:term "," x:term "," y:term "," z:term : tactic =>
  `(tactic| (
    apply caso (t:=$t) (s:=111) (x:=$x) (y:=$y) (z:=$z)
    · refine ⟨⟨?_,?_⟩,⟨?_,?_⟩,⟨iterar 16 $y/4096,?_⟩,?_⟩ <;>
        (try unfold Padre) <;> decide +kernel
    · refine ⟨⟨?_,?_⟩,⟨?_,?_⟩,?_⟩ <;> (try unfold Padre) <;> decide +kernel
    · decide +kernel
    rw [Inicio];decide +kernel))

theorem dos (h : r=308863 ∨ r=112255) : Caso r := by
  rcases h with rfl|rfl
  · muestra 763, 661878070359679, 550942961173243, 795150516289647
  muestra 1383, 451738205468287, 376023917004135, 542697943007343

attribute [local irreducible] T iterar peso QuinceMenos.pendientes
set_option maxHeartbeats 670000
set_option maxRecDepth 4000

theorem excluye (p : Padre r) (q : Padre s) (l : peso 16 r=11) (v : peso 16 s=11)
    (a : Identicos r s d) (g : ¬especial s) (j : Juntos r s)
    (f : r=308863 ∨ r=112255) : False := by
  have u (i k : ℕ) (b : iterar 16 (P r i) ≡ iterar 16 (P s k) [MOD 2^98]) :
      Camino (P s k) → Camino (P r i) := by
    have z : Par (P r i) (P s k) 98 :=
      ⟨by rw [(dentro p _).2,(dentro q _).2];exact j,b⟩
    exact fun h=>lleva h (esta (dentro p i)) (inverso z)
  obtain ⟨e,k,h⟩ := alinea p q l v a g u
  obtain ⟨i,b,n⟩ := dos f
  exact n (u _ _ (k _) (CodexBEmisorObligado.camino (dentro q _) v g ((pasa p q h).mp b)))

end CodexBDosEspeciales
#print axioms CodexBDosEspeciales.corto
#print axioms CodexBDosEspeciales.dos
#print axioms CodexBDosEspeciales.excluye
