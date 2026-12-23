import CodexBBolaDeLaCarta

/- Codex B · Si hubiera otra clase, su bola ordenada completa se
   realizaría en cada clase de enteros a estas escalas. Cada enlace
   autoriza hasta 45 pasos por lado y se cuentan los de cierre. -/
namespace CodexBRedEnUno
open CodexBEncuentroDieciseis (viajero)
open CodexBBolaDeLaCarta (Vista Bola bola)
open CodexBCartaEnUno (Tramo lab testigo copia)
open CodexBBrechaDelMapa (Brecha)
open IgualdadIdentitaria
attribute [local irreducible] Salidas.T Salidas.iterar Reinicios.peso QuinceMenos.pendientes
variable {x y z m R r : ℕ}

def radio (R : ℕ) := R*45+45
def Igual (R x y : ℕ) := ∃ F, Vista R x y F
def Reconoce (R x : ℕ) := ∀ y, viajero y → Igual R x y → y=x

theorem padre {F : ℕ → ℕ → Prop} (g : Vista R x y F) : x%589824=y%589824 :=
  g.etiqueta g.centro

theorem viajeros (g : Igual R x y) (h : viajero x) : viajero y := by
  obtain ⟨_,p⟩ := g
  rw [viajero,←padre p]
  exact h

theorem sobrevive (h : viajero x) (a : ¬Identicos x 1)
    (f : Tramo m) (p : 0<m) (b : Brecha m (radio R)) (e : 0<z) (B : ℕ) :
    ∃ y, B<y ∧ x<y ∧ x ≡ y [MOD 6^(radio R)*589824] ∧
      viajero y ∧ Igual R x y ∧ Identicos y z := by
  have l := CodexBEncuentroDieciseis.grande h
  obtain ⟨y,c,t,g,w,r⟩ := copia f p b (by decide : 0<589824) (by omega : 0<x) a e B
  have u : Igual R x y := bola w le_rfl
  exact ⟨y,c,t,g,viajeros u h,u,r⟩

theorem en_uno (h : viajero x) (f : Tramo m) (p : 0<m)
    (b : Brecha m (radio R)) :
    ∃ y, viajero y ∧ Igual R x y ∧ Identicos y 1 := by
  have l := CodexBEncuentroDieciseis.grande h
  obtain ⟨y,_,c,t⟩ := testigo f p b (by decide : 0<589824) (by omega : 0<x)
  have u : Igual R x y := bola c le_rfl
  exact ⟨y,viajeros u h,u,t⟩

theorem laboratorio (h : viajero x) (r : R≤11) :
    ∃ y, viajero y ∧ Igual R x y ∧ Identicos y 1 :=
  en_uno h lab (by decide) (CodexBDosUmbrales.laboratorio (by unfold radio;omega))

theorem grande (f : Tramo (2^71)) (h : viajero x) (r : R≤1268981416) :
    ∃ y, viajero y ∧ Igual R x y ∧ Identicos y 1 :=
  en_uno h f (by decide) (CodexBDosUmbrales.grande (by unfold radio;omega))

theorem limite (f : Tramo (2^71)) (h : viajero x)
    (a : ¬Identicos x 1) (q : Reconoce R x) : 1268981416<R := by
  by_contra! r
  obtain ⟨y,t,e,v⟩ := grande f h r
  exact a ((q y t e) ▸ v)

end CodexBRedEnUno
#print axioms CodexBRedEnUno.sobrevive
#print axioms CodexBRedEnUno.en_uno
#print axioms CodexBRedEnUno.laboratorio
#print axioms CodexBRedEnUno.grande
#print axioms CodexBRedEnUno.limite
