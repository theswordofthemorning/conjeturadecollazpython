import CodexBUnionReal

/- Codex B · J es la asignación parcial que registra únicamente
   encuentros con un menor. Cero se reserva para el final de cadena. -/
namespace CodexBImagenReal
open CodexBComponente CodexBComponenteAbierta CodexBBalanceReal
open CodexBUnionReal CodexBCima CodexBFila CodexBVuelta IgualdadIdentitaria
variable {x y n b : ℕ}

theorem de_baja (s : Pierde b y) : ∃ x, Admite x ∧ cima x=b+1 ∧ J x=y := by
  have g := ((cuando b).mp ⟨y,s⟩).1
  have v : Fila ((b+1)/2) := by unfold Fila;omega
  obtain ⟨x,⟨p,q⟩,_⟩ := CodexBCima.sobre v
  have f := (es_cima p.1).2.2
  have e : cima x=b+1 := by omega
  exact ⟨x,p,e,(formula p e).trans (CodexBUnionReal.unico s)⟩

theorem imagen (p : Admite y) :
    (∃ x, Admite x ∧ J x=y) ↔ ¬Raices.Minimo y := by
  rw [←falta p,not_not]
  constructor
  · rintro ⟨x,q,rfl⟩
    exact ⟨_,pierna q (by have := p.1;omega)⟩
  rintro ⟨b,t⟩
  obtain ⟨x,h,_,q⟩ := de_baja t
  exact ⟨_,h,q⟩

theorem terminal (p : Admite x) : J x=0 ↔ Vuelta (fila x) := by
  have e := (es_cima p.1).1
  rcases clasifica p (b:=cima x-1) (by omega) with ⟨a,q⟩|⟨a,q⟩
  · exact iff_of_true q a
  exact iff_of_false q.1.1.ne' a

theorem ultimo (v : Vuelta n) : ∃! x, Admite x ∧ fila x=n ∧ J x=0 := by
  obtain ⟨x,⟨p,t⟩,g⟩ := CodexBCima.sobre v.1
  exact ⟨x,⟨p,t,(terminal p).mpr (t.symm ▸ v)⟩,
    fun _ ⟨u,h,_⟩=>g _ ⟨u,h⟩⟩

theorem criterio : Collatz ↔ ∀ y, Admite y → 1<y → ∃! x, Admite x ∧ J x=y := by
  constructor
  · intro c y q l
    have v : ¬Raices.Minimo y := fun h=>l.not_ge
      (h.2 1 (by decide) ((llega_a_1_iff _).mp (c y (by omega))))
    obtain ⟨x,p,w⟩ := (imagen q).mpr v
    exact ⟨_,⟨p,w⟩,fun z r=>CodexBUnionReal.inyectiva r.1 p
      (by have := r.2;omega) (r.2.trans w.symm)⟩
  intro h y p
  obtain ⟨m,u,e,_⟩ := Raices.existe p
  have q := CodexBEntrada.cumple u
  have a : m=1 := by
    have g := u.1
    by_contra! t
    obtain ⟨x,r,_⟩ := h m q (by omega)
    exact (imagen q).mp ⟨x,r⟩ u
  exact (llega_a_1_iff _).mpr (by rwa [a] at e)

end CodexBImagenReal

#print axioms CodexBImagenReal.de_baja
#print axioms CodexBImagenReal.imagen
#print axioms CodexBImagenReal.terminal
#print axioms CodexBImagenReal.criterio
