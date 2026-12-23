import CodexBFilasPorClase

/- Codex B · Para cada palabra, incluida la vacía, hay un único
   resto a cada extremo. La variable de fila es común a ambos. -/
namespace CodexBDosRestosDeFila
open CodexBArranque CodexBTextoDeUves CodexBInventarioDePesos
open CodexBPalabrasDeRed CodexBExcesoDeTexto CodexBFilasPorClase
open CodexBPalabrasReales
open CodexBFilasDeLectura (total)
open CodexBNudoDeV (En dentro)
attribute [local irreducible] Salidas.T Salidas.iterar Reinicios.peso QuinceMenos.pendientes
  padres extra palabras filas
variable {i r s n u v x y z w : ℕ} {L K : List Pieza} {a : ℕ → Bool} {d : Pieza}

abbrev Fila := ℕ × List Pieza
def relacion (m : Fila) (x y : ℕ) := En m.1 x ∧ lee m.2 x y
def sale (m : Fila) (x : ℕ) := ∃ y, relacion m x y
def llega (m : Fila) (y : ℕ) := ∃ x, relacion m x y

theorem ultimo (h : lee L x y) (g : lee L u v) (e : x%589824=u%589824) :
    y%589824=v%589824 := by
  induction L generalizing x u with
  | nil =>
    rw [lee] at h g
    rwa [←h,←g]
  | cons d L ih =>
    obtain ⟨z,p,q⟩ : ∃ z, enlace d x z ∧ lee L z y := h
    obtain ⟨w,f,j⟩ : ∃ w, enlace d u w ∧ lee L w v := g
    apply ih q j
    cases d <;> rw [enlace] at p f <;> exact p.2.1.2.trans f.2.1.2.symm

theorem lineal (h : (r,L)∈filas a n i) :
    ∃ s, Padre s ∧ ∃ u<2^(14*n), ∃ v<3^total L, ∀ x y, relacion (r,L) x y ↔
      ∃ k, x=P r (u+2^(14*n)*k) ∧ y=P s (v+3^total L*k) := by
  obtain ⟨g,f⟩ := pertenece.mp h
  have p := (clase.mp g).1
  obtain ⟨_,t,x,y,q,e,_⟩ := (exactas p).mp f
  by_cases l : L=[]
  · subst L
    rw [largo] at t
    subst n
    refine ⟨r,p,0,by decide,0,by decide,fun w z=>?_⟩
    simp only [relacion,lee,CodexBFilasDeLectura.total,mul_zero,pow_zero,one_mul,zero_add]
    exact ⟨fun ⟨b,j⟩=>⟨_,CodexBNudoDeV.origen b,j ▸ CodexBNudoDeV.origen b⟩,
      fun ⟨k,b,j⟩=>⟨b.symm ▸ dentro p k,b.trans j.symm⟩⟩
  have ps : Padre (y%589824) := by
    obtain ⟨_,_,s,b,_,_,_,_,_,c⟩ := existe p f
    have j := ultimo e (c 0) (q.2.trans (dentro p _).2.symm)
    rw [(dentro b _).2] at j
    rwa [j]
  obtain ⟨u,j,v,k,c⟩ := CodexBFilasDeLectura.filas l e
  rw [t] at j c
  rw [q.2] at c
  refine ⟨_,ps,u,j,v,k,fun w z=>?_⟩
  constructor
  · rintro ⟨b,d⟩
    have s0 : En (y%589824) z := ⟨ps,ultimo d e (b.2.trans q.2.symm)⟩
    rw [CodexBNudoDeV.origen b,CodexBNudoDeV.origen s0] at d ⊢
    obtain ⟨m,h0,h1⟩ := (c _ _).mp d
    exact ⟨m,congrArg (P r) h0,congrArg (P _) h1⟩
  rintro ⟨m,rfl,rfl⟩
  exact ⟨dentro p _,(c _ _).mpr ⟨m,rfl,rfl⟩⟩

theorem limite (h : (r,L)∈filas a n i) : total L≤14*n := by
  obtain ⟨g,f⟩ := pertenece.mp h
  obtain ⟨_,t,x,y,_,e,_⟩ := (exactas (clase.mp g).1).mp f
  rw [←t]
  clear * - e
  induction L generalizing x with
  | nil => rfl
  | cons d L ih =>
    obtain ⟨z,p,q⟩ : ∃ z, enlace d x z ∧ lee L z y := e
    have b := CodexBBandaDeCatorce.precioMax p
    have m := ih z q
    rw [total,largo];omega

end CodexBDosRestosDeFila
#print axioms CodexBDosRestosDeFila.ultimo
#print axioms CodexBDosRestosDeFila.lineal
#print axioms CodexBDosRestosDeFila.limite
