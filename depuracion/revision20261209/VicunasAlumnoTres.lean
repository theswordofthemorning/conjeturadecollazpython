import VicunasCorte

namespace VicunasAlumnoTres
open VicunasMenores

theorem dos_mitades (x : ℕ) : I 2 (4*x)=x ∧ S 2 (4*x)=0 := by
  have h₁ : T (4*x)=2*x := by unfold T; split <;> omega
  have h₂ : T (2*x)=x := by unfold T; split <;> omega
  simp [I,S,h₁,h₂]
  omega

/-- Al cabo de l+2 pasos, el alumno m−3 lleva dos impares menos. -/
theorem rampa (l u : ℕ) (hu : 0<u) :
    I (l+2) (2^(l+2)*u-1) = 9*(3^l*u)-1 ∧
    I (l+2) (2^(l+2)*u-4) = 3^l*u-1 ∧
    S (l+2) (2^(l+2)*u-1) = l+2 ∧ S (l+2) (2^(l+2)*u-4) = l := by
  have hpos : 0<2^l*u := by positivity
  have ha : 2^(l+2)*u-4=4*(2^l*u-1) := by
    have h : 2^(l+2)*u=4*(2^l*u) := by rw [pow_add]; ring
    rw [h]; omega
  have h₁ := racha_construida (l+2) u hu
  have h₂ := racha_construida l u hu
  have hd := dividir 2 l (4*(2^l*u-1))
  rw [(dos_mitades _).1,(dos_mitades _).2,h₂.1,h₂.2] at hd
  rw [Nat.add_comm 2 l] at hd
  rw [ha]
  refine ⟨?_,hd.1,h₁.2,by simpa using hd.2⟩
  rw [h₁.1,pow_add]
  congr 1
  ring

/-- A los dos pasos de la cima de una sola división, los dos alumnos
reducidos llevan el mismo contador total gracias a su diferencia inicial. -/
theorem intermedios (v : ℕ) :
    I 2 (2+4*v)=3*v+2 ∧ I 2 (8+4*(3*v))=3*v+2 ∧
    S 2 (2+4*v)=1 ∧ S 2 (8+4*(3*v))=0 := by
  have ha := traslado 2 2 v
  have hb := traslado 2 8 (3*v)
  norm_num [show S 2 2=1 by decide,show I 2 2=2 by decide,
    show S 2 8=0 by decide,show I 2 8=2 by decide] at ha hb
  exact ⟨by omega,by omega,by omega,by omega⟩

/-- z=8v+3 y z=8v+7 desembocan respectivamente en 9X+1 y 9X−1. -/
theorem signos (v : ℕ) :
    (I 3 (2+8*v)=3*v+1 ∧ I 3 (26+8*(9*v))=9*(3*v+1)+1 ∧
      S 3 (2+8*v)=S 3 (26+8*(9*v))) ∧
    (I 3 (6+8*v)=9*v+8 ∧ I 3 (62+8*(9*v))+1=9*(9*v+8) ∧
      S 3 (6+8*v)=S 3 (62+8*(9*v))) := by
  have h₁ := traslado 3 2 v
  have h₂ := traslado 3 26 (9*v)
  have h₃ := traslado 3 6 v
  have h₄ := traslado 3 62 (9*v)
  change I 3 (2+8*v)=I 3 2+3^(S 3 2)*v ∧ _ at h₁
  norm_num [show S 3 2=1 by decide,show I 3 2=1 by decide,
    show S 3 26=1 by decide,show I 3 26=10 by decide,
    show S 3 6=2 by decide,show I 3 6=8 by decide,
    show S 3 62=2 by decide,show I 3 62=71 by decide] at h₁ h₂ h₃ h₄
  exact ⟨⟨by omega,by omega,by omega⟩,⟨by omega,by omega,by omega⟩⟩

end VicunasAlumnoTres

#print axioms VicunasAlumnoTres.dos_mitades
#print axioms VicunasAlumnoTres.rampa
#print axioms VicunasAlumnoTres.intermedios
#print axioms VicunasAlumnoTres.signos
