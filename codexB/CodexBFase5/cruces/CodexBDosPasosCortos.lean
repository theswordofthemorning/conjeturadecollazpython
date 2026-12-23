import CodexBDosExcepciones
import CodexBVSinRepetir

/- Codex B · Las dos excepciones también conservan el orden,
   la primera V y el enlace con el siguiente viajero. -/
namespace CodexBDosPasosCortos
open Salidas Reinicios IgualdadIdentitaria CodexBArranque CodexBNudoDeV
open CodexBOncePrefijo CodexBUltimoBrazo CodexBDosExcepciones
open CodexBPasoVeintiocho CodexBTramosAltos CodexBParejasOnce
attribute [local irreducible] T iterar peso camino QuinceMenos.pendientes
variable {r s d k x y z : ℕ}

def Breve (r d k : ℕ) :=
  (r%65536=47871 ∧ d=14 ∧ k=9) ∨ (r%65536=53759 ∧ d=15 ∧ k=10)

theorem peso_r (b : Breve r d k) : peso d r=k+1 := by
  rcases b with ⟨e,rfl,rfl⟩|⟨e,rfl,rfl⟩
  · exact (cabecera14 e).1
  exact (cabecera15 e).1

theorem reloj (b : Breve r d k) (p : En r x) : peso d x=k+1 := by
  rw [origen p,traslada _ (by rw [Breve] at b;omega : d≤16),peso_r b]

theorem gana (b : Breve r d k) (p : Cita r s d x y) : x<y ∧ 6*V x≤5*V y := by
  have c := BasesPadres.cota d x
  rw [reloj b p.1,p.2.2,V] at c
  have u : r≤x := p.1.2 ▸ Nat.mod_le x 589824
  rw [V,V]
  rcases b with ⟨e,rfl,rfl⟩|⟨e,rfl,rfl⟩ <;> omega

theorem corto (b : Breve r d k) (p : Cita r s d x y) : Corto (d+k) x y := by
  obtain ⟨a,v⟩ := gana b p
  have g : d≤16 := by rw [Breve] at b;omega
  have c : 0<d := by rw [Breve] at b;omega
  have j : d+k+1=d+peso d x := by rw [reloj b p.1];omega
  have u := mayor (CodexBPadresAltos.todas p.1.1) (CodexBTachaPadres.padres.2 _ p.1.1).1
    (x/589824)
  rw [←origen p.1] at u
  have t := CodexBDireccionPar.anterior x (d-1)
  rw [Nat.sub_add_cancel c,p.2.2,show d-1+peso d x=d+k by omega] at t
  refine ⟨⟨a,by have := cuatro p.2.1;omega,⟨by rw [j,CodexBUveReal.atajo,p.2.2],?_⟩,t⟩,
    by rw [Breve] at b;omega,v,?_⟩
  · intro i l h
    rw [j] at h
    obtain ⟨o,w,z,e⟩ := clasica l h
    have := u.1 o w (z.trans g)
    omega
  intro i h
  have f : x≤V y := by rw [V];omega
  by_cases l : i=0
  · rw [l,camino];omega
  rw [j] at h
  obtain ⟨o,_,z,q⟩ := clasica (by omega) h
  have w : iterar o x≤2^16*V y :=
    (bruto _ _).trans (Nat.mul_le_mul (Nat.pow_le_pow_right (by decide) (z.trans g)) f)
  omega

theorem clasifica (b : Breve r d k) (e : s%9=1) (h : peso 16 r=11)
    (p : En r x) (q : En s y) (a : x<y) (u : iterar z x=V y) :
    (d=z ∧ peso z x=k+1) ∨ (28≤z ∧ 19≤peso z x) := by
  have j : Dificil r s := ⟨h,.inr e⟩
  by_cases c : z<28
  · have f := CodexBParejasOnce.clasifica p q j a c.le u
    have t := (f.resolve_right fun v=>c.ne v.1).2
    have m : d=z := by rw [Breve] at b;rw [Rara] at t;omega
    exact .inl ⟨m,by rw [←m];exact reloj b p⟩
  have v := cuatro p
  refine .inr ⟨by omega,CodexBRelojVeintiocho.diecinueve (by omega)
    (by rw [u,V];omega) (by rw [u,V];omega) ?_⟩
  intro l
  subst z
  have w := (CodexBParejasOnce.clasifica p q j a le_rfl u).resolve_left
    (by rintro ⟨_,f⟩;rw [Rara] at f;omega)
  rw [(CodexBPasoVeintiocho.pasos (CodexBCincoPuertas.cinco q.1) w.2).1,h]

end CodexBDosPasosCortos
#print axioms CodexBDosPasosCortos.reloj
#print axioms CodexBDosPasosCortos.gana
#print axioms CodexBDosPasosCortos.corto
#print axioms CodexBDosPasosCortos.clasifica
