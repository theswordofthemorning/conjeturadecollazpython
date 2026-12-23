import CodexBRetiro27

/- Codex B · Una rama llega a la primera cima. La otra ya tiene
   un líder mayor, que pierde esa salida al incorporarse la cima. -/
namespace CodexBAristaRecta
open Salidas CodexBFila CodexBCima CodexBRectas CodexBInversasRectas
open CodexBRecorrido CodexBPrimerExceso CodexBTechoFisico
variable {x y a b s : ℕ} {X H A Y S : Recta} {j k m n d : ℕ}

theorem fusion (p : Admite x) (h : cima x=b+1) (q : 0<a) (u : a<y)
    (e : Sale b a (b+1)) (w : Lider b s y)
    (r : Sale (b+1) (b+1) s) (v : b+1<s) : L x=y := by
  refine unico_por_altura (retiro p h) ⟨⟨s,w⟩,?_⟩
  rintro ⟨z,_,_,f,t⟩
  have l := unico f (CodexBTechoFisico.sigue w.2.2.1 v)
  subst z
  exact t a q u (prolonga e (by omega) r)

def test (X H A Y S : Recta) (j k m n d : ℕ) : Bool :=
  let B := pred H
  CodexBRectas.adm X && racha H j X && decide (0<H.base ∧ 0<A.base ∧ 0<Y.base) &&
    lt A Y && le Y B && lt H S && lt B H && lt B S &&
    via B H k A && via H S m H && via B S n Y && protege B Y d S

theorem certifica (h : test X H A Y S j k m n d=true) (t : ℕ) :
    Admite (valor X t) ∧ cima (valor X t)=valor H t ∧ L (valor X t)=valor Y t := by
  simp only [test,Bool.and_eq_true,decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨u,r⟩,⟨ph,pa,py⟩⟩,l⟩,w⟩,s⟩,q⟩,e⟩,f⟩,v⟩,c⟩,z⟩ := h
  have p := CodexBRectas.admite u t
  have g := pico r t
  have b := anterior ph t
  refine ⟨p,g,fusion (a:=valor A t) p (g.trans b) (by unfold valor;omega)
    (estricto l t) (by rw [←b];exact sale f q t)
    (CodexBInversasRectas.lider py w e c z t) ?_ ?_⟩
  · rw [←b];exact sale v s t
  rw [←b]
  exact estricto s t

end CodexBAristaRecta

#print axioms CodexBAristaRecta.fusion
#print axioms CodexBAristaRecta.certifica
