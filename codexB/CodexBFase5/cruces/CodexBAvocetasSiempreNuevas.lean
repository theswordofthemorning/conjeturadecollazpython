import CodexBAvocetasReducirExcepciones

/- Codex B · R683 · Avocetas. Hay excepciones sin ninguna de las dos predecesoras a profundidades arbitrarias. Se da una familia explícita cada dieciocho niveles. -/
namespace CodexBAvocetasSiempreNuevas
open CodexBAvocetasDosBordes (W Derecha)
open CodexBAvocetasReflejo (menos retro)
open CodexBAvocetasPesoReflejado (cuenta sigue)
open CodexBAvocetasReducirExcepciones (Nueva duplica)
attribute [local irreducible] CodexBAvocetasReflejo.retro CodexBAvocetasPesoReflejado.cuenta

variable {b j : ℕ}

theorem dos_pasos (e : 2^(b+2)=14+27*j) :
    j%2=0 ∧ menos (menos (W j))=2^b*2 ∧
    W j%2=0 ∧ menos (W j)%2=1 := by
  rw [pow_add] at e
  have t : menos (W j)=5+9*j := by unfold W menos;split <;> omega
  rw [t,W]
  unfold menos
  split <;> omega

theorem previo (e : 2^(b+2)=14+27*j) :
    retro (b+2) (W j)=2 ∧ cuenta (b+2) (W j)=1 := by
  obtain ⟨_,g,t,r⟩ := dos_pasos e
  have h := duplica b 0 2
  rw [add_zero,retro,cuenta] at h
  rw [retro,retro,cuenta,cuenta,g,t,r,h.1,h.2]
  exact ⟨rfl,rfl⟩

theorem nueva (e : 2^(b+2)=14+27*j) : Nueva (b+3) j := by
  obtain ⟨f,g⟩ := previo e
  have p := (dos_pasos e).1
  refine ⟨?_,fun d l t=>?_,fun t=>by omega⟩
  · have q : retro (b+3) (W j)=1 ∧ cuenta (b+3) (W j)=1 := by
      obtain ⟨_,u,t,r⟩ := dos_pasos e
      rw [retro,retro,cuenta,cuenta,u,t,r,(duplica b 1 2).1,(duplica b 1 2).2]
      decide +kernel
    have h := sigue q.1 1
    rw [Derecha,h.1,h.2,q.2]
    decide
  have a := t.1
  rw [show d+1=b+2 by omega,f] at a
  omega

theorem parametro (n : ℕ) : ∃ j, 2^(15+18*n+2)=14+27*j := by
  induction n with
  | zero => exact ⟨4854,by decide⟩
  | succ n ih =>
    obtain ⟨j,e⟩ := ih
    refine ⟨135926+262144*j,?_⟩
    rw [show 15+18*(n+1)+2=15+18*n+2+18 by omega,pow_add _ _ 18,e]
    ring

theorem cada_dieciocho (n : ℕ) : ∃ j, Nueva (18+18*n) j := by
  obtain ⟨j,e⟩ := parametro n
  rw [show 18+18*n=15+18*n+3 by omega]
  exact ⟨j,nueva e⟩

theorem sin_tope (H : ℕ) : ∃ d>H, ∃ j, Nueva d j :=
  ⟨_,show H<18+18*H by omega,cada_dieciocho H⟩

end CodexBAvocetasSiempreNuevas
#print axioms CodexBAvocetasSiempreNuevas.dos_pasos
#print axioms CodexBAvocetasSiempreNuevas.previo
#print axioms CodexBAvocetasSiempreNuevas.nueva
#print axioms CodexBAvocetasSiempreNuevas.parametro
#print axioms CodexBAvocetasSiempreNuevas.cada_dieciocho
#print axioms CodexBAvocetasSiempreNuevas.sin_tope
