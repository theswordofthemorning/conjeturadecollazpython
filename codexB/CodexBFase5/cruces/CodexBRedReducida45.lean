import CodexBRedConRelevos

/- Codex B · El padre pesado sólo aporta una pareja de fechas por
   excepción. Se puede elegir el brazo de la V de forma independiente
   para cada n, o pagar una fecha más únicamente en el bloque ligero. -/
namespace CodexBRedReducida45
open Salidas (iterar)
open CodexBDosRelevos (X Y px py llegaX llegaY es)
open CodexBPuestoLigero (ligero)
open CodexBRedConRelevos
open CodexBEncuentroDieciseis (viajero)
open IgualdadIdentitaria (Identicos)
attribute [local irreducible] Salidas.T iterar QuinceMenos.pendientes

def banda (R : ℕ → Prop) (D : ℕ) (w i : ℕ) := R w ∧ 16≤ i ∧ i≤D
def brazo (f : ℕ → Bool) (w i : ℕ) :=
  ∃ n, if f n then w=X n ∧ (i=32 ∨ i=33) else w=Y n ∧ (i=43 ∨ i=44)
def nucleo (f : ℕ → Bool) (w i : ℕ) := banda ligero 45 w i ∨ brazo f w i
def conecta (L : Regla) (w i : ℕ) := i=1 ∨ L w i

variable {x y D : ℕ} {L : Regla} {R : ℕ → Prop}

theorem agrega (h : releva L) : releva (conecta L) := by
  intro z l
  obtain ⟨w,p,i,a,b,e⟩ := h z l
  exact ⟨w,p,i,Or.inr a,Or.inr b,e⟩

theorem basta_uno (h : releva L) (p : viajero x) (q : viajero y) :
    grupo (conecta L) x y ↔ Identicos x y :=
  completa (agrega h) ⟨p,1,by decide,Or.inl rfl⟩ ⟨q,1,by decide,Or.inl rfl⟩

theorem turnos (h : CodexBDosRelevos.cubre R) : releva (banda R 45) := by
  intro z l
  obtain ⟨w,p,r,i,a,e⟩ := h z l
  exact ⟨w,p,16+i,⟨r,by omega,by omega⟩,⟨r,by omega,by omega⟩,e⟩

theorem veintinueve (h : CodexBDosRelevos.cubre R)
    (p : viajero x) (a : R x) (q : viajero y) (b : R y) :
    grupo (banda R 45) x y ↔ Identicos x y :=
  completa (turnos h) ⟨p,16,by decide,a,le_rfl,by decide⟩ ⟨q,16,by decide,b,le_rfl,by decide⟩

theorem basta_brazo (f : ℕ → Bool) : releva (nucleo f) := by
  intro z l
  rcases CodexBFaltaUnaClase.alcance l with ⟨w,p,i,a,e⟩|h
  · exact ⟨w,p.1,16+i,Or.inl ⟨p,by omega,by omega⟩,Or.inl ⟨p,by omega,by omega⟩,e⟩
  let n := z/282429536481
  cases u : f n with
  | true =>
    refine ⟨X n,px,32,Or.inr ⟨n,?_⟩,Or.inr ⟨n,?_⟩,llegaX.trans (es h).symm⟩
    · rw [u];exact ⟨rfl,Or.inl rfl⟩
    rw [u];exact ⟨rfl,Or.inr rfl⟩
  | false =>
    refine ⟨Y n,py,43,Or.inr ⟨n,?_⟩,Or.inr ⟨n,?_⟩,llegaY.trans (es h).symm⟩
    · rw [u];exact ⟨rfl,Or.inl rfl⟩
    rw [u];exact ⟨rfl,Or.inr rfl⟩

theorem reducida (f : ℕ → Bool) (p : viajero x) (q : viajero y) :
    grupo (conecta (nucleo f)) x y ↔ CodexBRedDePlazo.grupo 45 x y :=
  (basta_uno (basta_brazo f) p q).trans (CodexBUmbralExacto.identidad p q).symm

theorem sin_pesados : releva (banda ligero 46) := by
  intro z l
  obtain ⟨w,p,i,a,e⟩ := CodexBVDeLaExcepcion.un_paso l
  exact ⟨w,p.1,16+i,⟨p,by omega,by omega⟩,⟨p,by omega,by omega⟩,e⟩

theorem reducida46 (p : viajero x) (q : viajero y) :
    grupo (conecta (banda ligero 46)) x y ↔ Identicos x y :=
  basta_uno sin_pesados p q

end CodexBRedReducida45
#print axioms CodexBRedReducida45.veintinueve
#print axioms CodexBRedReducida45.reducida
#print axioms CodexBRedReducida45.reducida46
