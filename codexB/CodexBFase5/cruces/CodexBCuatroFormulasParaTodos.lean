import CodexBAntesDeDosImpares

/- Codex B · R202. Sobre todos los inicios de dos impares
   consecutivos, el primer retorno se describe con cuatro
   filas. En dos se asciende por sustitución exacta. En las
   otras dos sólo queda reducir un número que ya ha bajado. -/
namespace CodexBCuatroFormulasParaTodos
open CodexBAntesDeDosImpares (toma sigue indice valor reduce par impar propia)
open CodexBDosSustituciones (Regla)
open CodexBInicioDeUnaSubida (crece funcional)
attribute [local irreducible] Salidas.T Salidas.iterar Reinicios.peso QuinceMenos.pendientes
variable {r s t : ℕ}
set_option maxHeartbeats 1750000

theorem cero : sigue 0=0 := by rw [sigue,toma,ite_eq_left (by decide)]

theorem dos (t : ℕ) : sigue (2*t)=3*t := by
  by_cases e : t=0
  · subst t;simpa using cero
  rw [sigue,propia (by omega),indice]
  omega

theorem previo (q : r%2=1) : sigue r=toma ((9*r-1)/2) := by
  rw [sigue,impar (by omega) (by omega),show (3*(6*r-1)+1)/4=(9*r-1)/2 by omega]

theorem siete (t : ℕ) : sigue (8*t+7)=9*t+8 := by
  rw [previo (by omega),propia (by omega),indice]
  omega

theorem uno (t : ℕ) : sigue (4*t+1)=toma (9*t+2) := by
  rw [previo (by omega),par (by omega) (by omega)]
  congr 1
  omega

theorem tres (t : ℕ) : sigue (8*t+3)=toma (27*t+10) := by
  rw [previo (by omega),impar (by omega) (by omega)]
  congr 1
  omega

theorem primera : sigue 1=0 := by
  have t := uno 0
  rw [show 4*0+1=1 by decide,show 9*0+2=2 by decide,par (by decide) (by decide),
    toma,ite_eq_left (by decide)] at t
  exact t

theorem limita (p : 0<t) : 4*toma t≤t+1 := by
  have h := (reduce p).1
  unfold valor at h
  split at h <;> omega

theorem cuatro (p : 0<r) :
    Regla r (sigue r) ∨
    (r%4=1 ∧ 16*sigue r≤9*r+3) ∨ (r%8=3 ∧ 32*sigue r≤27*r+7) := by
  rcases (show r%2=0 ∨ r%8=7 ∨ r%4=1 ∨ r%8=3 by omega) with a|a|a|a
  · obtain ⟨t,rfl⟩ := (show ∃ t, r=2*t from ⟨r/2,by omega⟩)
    exact .inl (.inl ⟨t,rfl,dos t⟩)
  · obtain ⟨t,rfl⟩ := (show ∃ t, r=8*t+7 from ⟨r/8,by omega⟩)
    exact .inl (.inr ⟨t,rfl,siete t⟩)
  · obtain ⟨t,rfl⟩ := (show ∃ t, r=4*t+1 from ⟨r/4,by omega⟩)
    have := limita (show 0<9*t+2 by omega)
    rw [uno]
    exact .inr (.inl ⟨a,by omega⟩)
  obtain ⟨t,rfl⟩ := (show ∃ t, r=8*t+3 from ⟨r/8,by omega⟩)
  have := limita (show 0<27*t+10 by omega)
  rw [tres]
  exact .inr (.inr ⟨a,by omega⟩)

theorem regla (h : Regla r s) : sigue r=s := by
  rcases h with ⟨t,rfl,rfl⟩|⟨t,rfl,rfl⟩
  · exact dos t
  exact siete t

theorem clasifica (p : 0<r) :
    Regla r (sigue r) ∨ (sigue r<r ∧ 32*sigue r≤27*r+7) := by
  rcases cuatro p with h|⟨_,h⟩|⟨e,h⟩
  · exact .inl h
  · exact .inr ⟨by omega,by omega⟩
  exact .inr ⟨by omega,h⟩

theorem exacta (p : 0<r) : r<sigue r ↔ Regla r (sigue r) := by
  refine ⟨fun g=>?_,crece p⟩
  exact (clasifica p).resolve_right (fun f=>g.not_ge f.1.le)

theorem donde (p : 0<r) : r<sigue r ↔ r%2=0 ∨ r%8=7 := by
  rw [exacta p]
  constructor
  · rintro (⟨t,e,_⟩|⟨t,e,_⟩) <;> omega
  intro g
  rcases cuatro p with h|⟨a,_⟩|⟨a,_⟩
  · exact h
  all_goals omega

theorem baja (p : 0<r) (h : ¬r<sigue r) :
    sigue r<r ∧ 32*sigue r≤27*r+7 :=
  (clasifica p).resolve_left (fun g=>h (crece p g))

end CodexBCuatroFormulasParaTodos
#print axioms CodexBCuatroFormulasParaTodos.dos
#print axioms CodexBCuatroFormulasParaTodos.siete
#print axioms CodexBCuatroFormulasParaTodos.uno
#print axioms CodexBCuatroFormulasParaTodos.tres
#print axioms CodexBCuatroFormulasParaTodos.clasifica
#print axioms CodexBCuatroFormulasParaTodos.exacta
#print axioms CodexBCuatroFormulasParaTodos.donde
#print axioms CodexBCuatroFormulasParaTodos.baja
