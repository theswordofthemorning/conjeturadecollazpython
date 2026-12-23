import CodexBPrimeraGanancia

/- Codex B · Una entrada directa usa como máximo 23 tritos.
   Sólo trece padres pueden necesitar la cuenta larga de 67. -/
namespace CodexBVentanaPorPadre
open CodexBTextoDeUves CodexBFilasDeLectura CodexBRutaAbierta
open CodexBCortesPorPadre CodexBSufijoDeCinco
variable {x y z i j n : ℕ} {L K : List Pieza}

def Ventana (x : ℕ) :=
  ∃ y z L K, y<x ∧ lee L x z ∧ lee K y z ∧ largo L≤unidades (x%589824) ∧
    largo K≤9 ∧ total K≤total L+cifras (x%589824)

def Compara (x y : ℕ) := (y<x → Ventana x) ∧ (x<y → Ventana y)

theorem simetria (p : Compara x y) : Compara y x := ⟨p.2,p.1⟩

theorem coste (h : lee L x z) : 2*total L≤23*largo L := by
  induction L generalizing x with
  | nil => rw [total,largo]
  | cons d L ih =>
    rw [lee] at h
    obtain ⟨w,p,q⟩ := h
    have := ih q
    have := CodexBBandaDeCatorce.precioMax p
    rw [total,largo]
    omega

theorem breve (p : Ruta x z i) (q : Ruta y z j) (h : y<x)
    (u : i≤unidades (x%589824)) (v : j≤2) : Ventana x := by
  obtain ⟨L,_,rfl,f⟩ := p
  obtain ⟨K,_,rfl,g⟩ := q
  have := coste g
  have := (limites (x%589824)).2
  exact ⟨y,z,L,K,h,f,g,u,by omega,by omega⟩

theorem larga (p : lee L x z) (q : lee K y z) (h : y<x)
    (u : largo L=2) (v : largo K≤9) (o : opuesto (x%589824)) : Ventana x := by
  obtain ⟨a,b⟩ := dos o
  induction K generalizing y with
  | nil =>
    rw [lee] at q
    have := (sube (abre p)).1
    omega
  | cons d K ih =>
    rw [largo] at v
    obtain ⟨w,g,r⟩ := (show ∃ w, enlace d y w ∧ lee K w z from q)
    rcases le_or_gt x w with l|l
    · refine ⟨y,z,L,d::K,h,p,q,by omega,v,?_⟩
      rw [b,total]
      exact CodexBSesentaYSiete.tritos p r l g (by omega) v (by omega)
    exact ih r l (by omega)

theorem opuesta (p : Ruta x z 2) (q : Ruta y z j) (h : y<x)
    (v : j≤9) (o : opuesto (x%589824)) : Ventana x := by
  obtain ⟨L,_,e,f⟩ := p
  obtain ⟨K,_,rfl,g⟩ := q
  exact larga f g h e v o

theorem directo (p : Ruta x y n) : Compara x y := by
  have h := (sube p).1
  refine ⟨fun l=>(l.not_ge h).elim,fun l=>?_⟩
  rcases ultima p with e|⟨d,z,m,_,a,_⟩
  · omega
  exact breve (quieta _) (CodexBRutaAbierta.una a) (orden a) (Nat.zero_le _) (ancho d).2

end CodexBVentanaPorPadre
#print axioms CodexBVentanaPorPadre.coste
#print axioms CodexBVentanaPorPadre.breve
#print axioms CodexBVentanaPorPadre.opuesta
#print axioms CodexBVentanaPorPadre.directo
