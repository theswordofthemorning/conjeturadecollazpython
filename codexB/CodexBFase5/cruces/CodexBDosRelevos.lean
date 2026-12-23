import CodexBFaltaUnaClase

/- Codex B · Dos subfamilias infinitas dan el mismo destino para
   cada índice n, a las fechas 32 y 43 respectivamente. -/
namespace CodexBDosRelevos
open Salidas (iterar)
open Reinicios (peso alzar)
open CodexBArranque (Padre P)
open CodexBEncuentroDieciseis (viajero)
open CodexBNudoDeV (dentro)
open CodexBPuestoLigero (ligero puesto)
open CodexBRutasDeRelevo (excepcion)
open CodexBVentanaPorCortes (visto)
open CodexBUmbralDeVentanas (abarca)
set_option maxRecDepth 40000
set_option maxHeartbeats 40000000

def Z (n : ℕ) := 87377889166 + 282429536481*n
def X (n : ℕ) := P 92923 (4926944 + 15925248*n)
def Y (n : ℕ) := P 524059 (3363460544 + 10871635968*n)
def GX (n : ℕ) := 70696263510836 + 228509902503936*n
def GY (n : ℕ) := 144785947670323370 + 467988280328060928*n

theorem padreX : Padre 92923 := by unfold Padre;decide +kernel
theorem padreY : Padre 524059 := by unfold Padre;decide +kernel
variable {n z : ℕ}

theorem px : viajero (X n) := by
  rw [viajero,X,(dentro padreX _).2]
  exact padreX

theorem py : viajero (Y n) := by
  rw [viajero,Y,(dentro padreY _).2]
  exact padreY

theorem pesoX : peso 16 (X n%589824)=13 := by
  rw [X,(dentro padreX _).2]
  decide +kernel

theorem pesoY : peso 16 (Y n%589824)=14 := by
  rw [Y,(dentro padreY _).2]
  decide +kernel

theorem saleX : iterar 16 (X n)=GX n := by
  have a := (CodexBResiduoTrazo.avanza 92923 16 2 (4926944+15925248*n)).1
  rw [show peso 16 92923=13 by decide +kernel,show iterar 16 92923=2260628 by decide +kernel] at a
  exact a.trans (by unfold GX;ring)

theorem saleY : iterar 16 (Y n)=GY n := by
  have a := (CodexBResiduoTrazo.avanza 524059 16 2 (3363460544+10871635968*n)).1
  rw [show peso 16 524059=14 by decide +kernel] at a
  have c : iterar 16 524059+3^(2+14)*3363460544=144785947670323370 := by decide +kernel
  exact a.trans (by rw [GY,←c];ring)

theorem llegaX : iterar 32 (X n)=Z n := by
  have a := (alzar 32 (X 0) (2187*n)).1
  rw [show peso 32 (X 0)=17 by decide +kernel,show iterar 32 (X 0)=87377889166 by decide +kernel] at a
  rw [show X n=X 0+2^32*(2187*n) by unfold X P;ring,a,Z]
  ring

theorem llegaY : iterar 43 (Y n)=Z n := by
  have a := (alzar 43 (Y 0) (729*n)).1
  rw [show peso 43 (Y 0)=18 by decide +kernel,show iterar 43 (Y 0)=87377889166 by decide +kernel] at a
  rw [show Y n=Y 0+2^43*(729*n) by unfold Y P;ring,a,Z]
  ring

theorem es (h : excepcion z) : z=Z (z/282429536481) := by
  rw [Z,←show z%282429536481=87377889166 from h,Nat.mod_add_div]

def cubre (R : ℕ → Prop) :=
  ∀ z, z%3≠0 → ∃ w, viajero w ∧ R w ∧ ∃ i≤28, iterar (16+i) w=z

theorem basta {R : ℕ → Prop} (l : ∀ w, ligero w → R w)
    (r : ∀ n, R (X n) ∨ R (Y n)) : cubre R := by
  intro z h
  rcases CodexBFaltaUnaClase.alcance h with ⟨w,p,i,a,e⟩|g
  · exact ⟨w,p.1,l w p,i,a,e⟩
  rcases r (z/282429536481) with u|u
  · exact ⟨_,px,u,16,by decide,llegaX.trans (es g).symm⟩
  exact ⟨_,py,u,27,by decide,llegaY.trans (es g).symm⟩

theorem izquierda : cubre (fun w=>ligero w ∨ ∃ n, w=X n) :=
  basta (fun _ p=>Or.inl p) (fun n=>Or.inl (Or.inr ⟨n,rfl⟩))

theorem derecha : cubre (fun w=>ligero w ∨ ∃ n, w=Y n) :=
  basta (fun _ p=>Or.inl p) (fun n=>Or.inr (Or.inr ⟨n,rfl⟩))

theorem cuarenta_y_cinco : abarca 45 := by
  intro z h
  obtain ⟨w,p,_,i,a,e⟩ := izquierda z h
  exact ⟨w,p,16+i,by omega,e⟩

end CodexBDosRelevos
#print axioms CodexBDosRelevos.pesoX
#print axioms CodexBDosRelevos.pesoY
#print axioms CodexBDosRelevos.saleX
#print axioms CodexBDosRelevos.saleY
#print axioms CodexBDosRelevos.llegaX
#print axioms CodexBDosRelevos.llegaY
#print axioms CodexBDosRelevos.izquierda
#print axioms CodexBDosRelevos.derecha
#print axioms CodexBDosRelevos.cuarenta_y_cinco
