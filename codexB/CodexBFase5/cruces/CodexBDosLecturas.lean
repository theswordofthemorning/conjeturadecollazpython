import CodexBPuertasCompatibles

/- Codex B · Una llegada en 14 y otra en 28 al mismo vértice
   obligan a una de dos igualdades lineales en el paso 16. -/
namespace CodexBDosLecturas
open Salidas Reinicios CodexBArranque CodexBRestosDeEntrada CodexBPuertasCompatibles
open CodexBDosExcepciones CodexBNudoCorto CodexBCincoPuertas CodexBUltimoBrazo
open CodexBNudoDeV (cuatro)
attribute [local irreducible] T iterar peso QuinceMenos.pendientes
variable {r s m x y z i j : ℕ}

theorem dos_pasos (h : y%4=3) : 4*iterar 2 y=3*V y+2 := by
  have a : T y=V y/2 := by rw [T,V,ite_eq_right (by omega)]
  rw [iterar,iterar,iterar,a,T,V]
  rw [ite_eq_right (by omega)]
  omega

theorem ordinaria (p : Nudo r s x z) (a : Cita m s 14 y z)
    (h : iterar 2 y%4096=puerta s) : 4*iterar 16 x=3*V y+2 := by
  obtain ⟨j,g,e⟩ := clave p
  have t := a.2.2
  let i := iterar 2 y/4096
  have u : iterar 2 y=puerta s+4096*i := by rw [←h,Nat.mod_add_div]
  rw [show 14=2+12 by decide,sumar,u,(levanta (cinco p.2.1.1) _).1,e] at t
  rw [show iterar 16 x=iterar 2 y by rw [g,u];omega]
  exact dos_pasos (cuatro a.1)

theorem otra (p : Nudo r s x z) (a : Cita m s 14 y z)
    (l : puerta s=3455) (b : y%65536=33279) : 4*iterar 16 x=9*V y+14 := by
  obtain ⟨j,g,e⟩ := clave p
  have d := alzar 14 33279 (4*(y/65536))
  rw [←mul_assoc,show 2^14*4=65536 by decide,
    show 33279+65536*(y/65536)=y by omega,show peso 14 33279=11 by decide +kernel,
    show iterar 14 33279=359830 by decide +kernel,a.2.2] at d
  rw [l] at e g
  rw [show iterar 12 3455=5536 by decide +kernel] at e
  rw [V];omega

theorem dos (p : Nudo r s x z) (a : Cita m s 14 y z) :
    4*iterar 16 x=3*V y+2 ∨ 4*iterar 16 x=9*V y+14 := by
  rcases puertas p a with b|⟨l,b⟩
  · exact Or.inl (ordinaria p a b)
  exact Or.inr (otra p a l b)

theorem con_par (g : iterar 14 x%4=2) (h : 4*iterar 16 x=3*V y+2) :
    iterar 14 x=V y := by
  have e : T (iterar 14 x)=iterar 14 x/2 := by rw [T,ite_eq_left (by omega)]
  rw [show 16=14+2 by decide,sumar,iterar,iterar,iterar,e,T,ite_eq_right (by omega)] at h
  omega

end CodexBDosLecturas
#print axioms CodexBDosLecturas.dos
#print axioms CodexBDosLecturas.con_par
