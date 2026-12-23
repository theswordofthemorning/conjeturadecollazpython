import CodexBDesplazaIndice

/- Codex B · Se transporta la secuencia completa de veredictos
   en el índice t mediante una sola suma. Es una identidad de la
   prueba de mínimo, que no presupone que los dos viajeros se reúnan. -/
namespace CodexBPatronPropio
open Salidas (iterar T)
open Reinicios CodexBArranque CodexBRedDeOmar CodexBPrevioDeV
open CodexBNudoDeV (En dentro)
open CodexBCuatroDescartes CodexBCortesPorPadre CodexBSeisSalidas
open CodexBDesplazaIndice CodexBCopiaDelCamino CodexBMismasEntradas
open CodexBCambiaTresSiete (Parecidas)
open CodexBProyeccionBinaria (Juntos)
attribute [local irreducible] T iterar peso QuinceMenos.pendientes
variable {r s x y d : ℕ}

def Identicos (r s d : ℕ) :=
  ∀ t, Minima (P r t) ↔ Minima (P s (t+d))

def Activo (r : ℕ) := ¬opuesto r ∧ ¬CodexBCortesPorPadre.corto r

def Coinciden (r s : ℕ) :=
    Parecidas (r%9) (s%9) ∧ ((unidades r=0 ∧ unidades s=0) ∨
    (Activo r ∧ Activo s ∧ peso 16 r=peso 16 s ∧ Juntos r s ∧ (especial r ↔ especial s)))

theorem lleva (p : En r x) (q : En s y) (l : Activo r) (g : Par x y 98)
    (e : Alinea r s x y) (b : especial r ↔ especial s) : ¬Minima x → ¬Minima y := by
  intro h
  have a := (CodexBCausasDeDescarte.normal (x:=x) (by rw [p.2];exact l.1)).mp h
  apply CodexBCausasDeDescarte.exacto.mpr
  by_cases f : previo x
  · exact .inl (pasa p q e f)
  rcases a with u|u|u
  · exact (f u).elim
  · exact .inr (.inl (CodexBCopiaDeLaCorta.pasa p q e g b l.2 f u))
  exact .inr (.inr (.inl (CodexBCopiaDelCamino.lleva u (esta q) g)))

theorem traslada (p : Padre r) (q : Padre s) (a : Coinciden r s) (c : Ajustado r s d) :
    Identicos r s d := by
  intro t
  have u := dentro p t
  have v := dentro q (t+d)
  have e := ternario a.1 c.2 t
  rcases a.2 with ⟨i,j⟩|⟨f,g,i,j,b⟩
  · exact directos u v e i j
  have h : Par (P r t) (P s (t+d)) 98 :=
    ⟨by rwa [u.2,v.2],binario i c.1 t⟩
  exact not_iff_not.mp ⟨lleva u v f h e b,lleva v u g (inverso h)
    (CodexBMismasEntradas.simetria e) b.symm⟩

theorem patron (p : Padre r) (q : Padre s) (a : Coinciden r s) :
    ∃ d<2^98*3^23, Identicos r s d := by
  obtain ⟨d,i,e⟩ := existe r s
  exact ⟨d,i,traslada p q a e⟩

set_option maxRecDepth 60000 in
theorem del327679 : Identicos 327679 111 47945975647 := by
  intro t
  have p : Padre 111 := by rw [Padre];decide +kernel
  exact directos (dentro CodexBDesde327679.padre t) (dentro p _)
    (ternario (by rw [Parecidas];decide) (by rw [Nat.ModEq];decide +kernel) t)
    (by decide +kernel) (by decide +kernel)

end CodexBPatronPropio
#print axioms CodexBPatronPropio.lleva
#print axioms CodexBPatronPropio.traslada
#print axioms CodexBPatronPropio.patron
#print axioms CodexBPatronPropio.del327679
