import CodexBDosPorCatorce

/- Codex B · La pertenencia a un padre a mitad del enlace ya
   fuerza el peso y la congruencia. No se presupone que el nuevo
   viajero sea mayor ni que su trayectoria esté en subida. -/
namespace CodexBIntermedioNecesario
open Salidas Reinicios CodexBArranque CodexBNudoDeV CodexBUltimoBrazo
open CodexBDosExcepciones CodexBCorteCatorce CodexBAgotaSubfamilia
open CodexBDosPorCatorce CodexBCincoPuertas
attribute [local irreducible] T iterar peso QuinceMenos.pendientes
variable {r s m x y z t : ℕ}

theorem diez (p : En r x) (q : En m y) (e : iterar 14 x=V y) : 10≤peso 14 r := by
  have a := cuatro q
  have h : peso 2 (V y)=1 := by
    have h1 : V y%2=0 := by rw [V];omega
    have h2 : T (V y)%2=1 := by rw [T,ite_eq_left h1,V];omega
    rw [peso,h1,peso,h2,peso]
  have u : 11≤peso 16 x := by rw [origen p,traslada _ le_rfl];exact (ancho p).1
  rw [show 16=14+2 by decide,Cota.sumaPeso,e,h,origen p,
    traslada _ (by decide : 14≤16)] at u
  omega

theorem necesario (p : Cita r m 14 x y) : Envia r (m%9) := by
  have a := diez p.1 p.2.1 p.2.2
  have d : 108∣3^peso 14 r*36 := by
    obtain ⟨i,h⟩ := Nat.exists_eq_add_of_le (show 1≤peso 14 r by omega)
    exact ⟨3^i,by rw [h,pow_add];ring⟩
  obtain ⟨j,f⟩ := d
  have e := p.2.2
  rw [origen p.1,origen p.2.1] at e
  generalize x/589824=u at e
  generalize y/589824=v at e
  rw [show P r u=r+2^14*(36*u) by rw [P];ring,(alzar _ _ _).1,
    ←mul_assoc,f,mul_assoc,show V (P m v)=V m+108*(16384*v) by rw [P,V,V];ring] at e
  have w := congrArg (·%108) e
  simp only [Nat.add_mul_mod_self_left] at w
  exact ⟨a,w.trans (sello p.2.1.1)⟩

theorem segundo (h : CodexBNudoCorto.Nudo r s x z) (a : Cita r m 14 x y) :
    Cita m s 14 y z ∧ iterar 2 m%4096=puerta s := by
  have e : iterar 14 y=V z :=
    (hereda a.2.1 a.2.2 (by decide : 0<14)).symm.trans h.2.2.2
  obtain ⟨j,l⟩ := h.2.2.1
  have g : iterar 2 y=puerta s+4096*j :=
    (hereda a.2.1 a.2.2 (by decide : 0<2)).symm.trans l
  have u : y=m+2^2*(4096*(36*(y/589824))) := by
    have f := origen a.2.1
    rw [P] at f;omega
  have v := congrArg (·%4096) g
  rw [u,(alzar _ _ _).1,mul_left_comm (3^_) 4096,Nat.add_mul_mod_self_left,
    Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt (cinco h.2.1.1).1] at v
  exact ⟨⟨a.2.1,h.2.1,e⟩,v⟩

end CodexBIntermedioNecesario
#print axioms CodexBIntermedioNecesario.diez
#print axioms CodexBIntermedioNecesario.necesario
#print axioms CodexBIntermedioNecesario.segundo
