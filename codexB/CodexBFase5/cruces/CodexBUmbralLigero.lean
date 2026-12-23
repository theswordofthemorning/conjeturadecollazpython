import CodexBCorteConRegla

/- Codex B · Si los únicos que pueden prestar un segundo paso o
   posterior son los de peso 11 o 12, el umbral sube de 45 a 46. -/
namespace CodexBUmbralLigero
open Salidas (T iterar sumar)
open CodexBPuestoLigero (ligero)
open CodexBDosRelevos (Z X Y)
open CodexBEncuentroDieciseis (viajero)
open CodexBRedConRelevos (Regla grupo completa dentro)
open CodexBRedReducida45 (conecta banda)
open CodexBCorteConRegla (corte conserva)
open IgualdadIdentitaria (Identicos)
set_option maxRecDepth 40000
set_option maxHeartbeats 30000000

def a : ℕ := 293903667026367
def b : ℕ := 19417308703

theorem pa : ligero a := by unfold ligero viajero;decide +kernel
theorem pb : ligero b := by unfold ligero viajero;decide +kernel
theorem llega : iterar 45 a=Z 0 := by decide +kernel
theorem se_unen : iterar 46 a=iterar 2 b := by decide +kernel
theorem mismo : Identicos a b :=
  (CodexBIdentidad.shortcut _ _).mpr ⟨46,2,se_unen⟩

theorem nunca (j : ℕ) : iterar j b≠Z 0 := by
  rcases le_total j 166 with l|l
  · exact CodexBRedDePlazo.sin (by decide +kernel : CodexBRedDePlazo.evita 166 b (Z 0)=true) l
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le l
  clear l
  rw [sumar,show iterar 166 b=1 by decide +kernel]
  have e : iterar k 1=1 ∨ iterar k 1=2 := by
    induction k with
    | zero => exact Or.inl rfl
    | succ i ih =>
      rw [sumar,iterar,iterar]
      rcases ih with h|h <;> rw [h] <;> decide
  rcases e with h|h <;> rw [h] <;> decide

attribute [local irreducible] T iterar QuinceMenos.pendientes a b Z
variable {L : Regla} {D : ℕ}

theorem impide (c : corte L (Z 0)) : ¬grupo L a b := by
  intro h
  obtain ⟨_,j,g⟩ := (conserva c h).mp ⟨pa.1,45,llega⟩
  exact nunca j g

theorem falla (u : ∀ w i, L w i → i≤16 ∨ (ligero w ∧ i≤45)) : ¬grupo L a b := by
  apply impide
  intro w p i h j e
  rcases u w i h with l|⟨q,l⟩
  · exact l.trans (CodexBNadieAntesDe16.nadie p e)
  exact l.trans (CodexBNadieAntesDe16.ligero q e)

def localL (D w i : ℕ) := ligero w ∧ i≤D
def vale (L : Regla) := ∀ x y, ligero x → ligero y → (grupo L x y ↔ Identicos x y)

theorem umbral : vale (localL D) ↔ 46≤D := by
  constructor
  · intro h
    by_contra! t
    exact falla (L:=localL D) (fun _ _ g=>Or.inr ⟨g.1,g.2.trans (by omega)⟩)
      ((h a b pa pb).mpr mismo)
  intro l x y p q
  refine ⟨CodexBRedConRelevos.misma,?_⟩
  intro e
  have r := (completa CodexBRedReducida45.sin_pesados (x:=x) (y:=y)
    ⟨p.1,16,by decide,p,le_rfl,by decide⟩ ⟨q.1,16,by decide,q,le_rfl,by decide⟩).mpr e
  exact dentro (fun _ _ g=>⟨g.1,g.2.2.trans l⟩) r

theorem entra (h : grupo L a b) :
    ∃ w, viajero w ∧ ∃ i j, L w i ∧ iterar j w=Z 0 ∧ j< i := by
  by_contra t
  apply impide (L:=L) _ h
  intro w p i f j e
  exact le_of_not_gt fun l=>t ⟨w,p,i,j,f,e,l⟩

theorem disyuntiva (u : ∀ w i, L w i → i≤45) (h : grupo L a b) :
    (∃ i, L (X 0) i ∧ 32< i) ∨ (∃ i, L (Y 0) i ∧ 43< i) := by
  obtain ⟨w,p,i,j,g,e,f⟩ := entra h
  have k := u w i g
  obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le (CodexBNadieAntesDe16.nadie p e)
  rcases (CodexBSoloDosRelevos.exacta p (by omega : d≤28)).mp e with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact Or.inl ⟨i,g,f⟩
  exact Or.inr ⟨i,g,f⟩

end CodexBUmbralLigero
#print axioms CodexBUmbralLigero.mismo
#print axioms CodexBUmbralLigero.falla
#print axioms CodexBUmbralLigero.umbral
#print axioms CodexBUmbralLigero.disyuntiva
