import CodexBCincoCopias

/- Codex B · Conservar una cabecera conserva el peso, la
   posibilidad de emitir en 14 y la de servir de entrada al recorrido
   de 33279 con diferencia dos. El número de la clase puede variar. -/
namespace CodexBProyeccionBinaria
open Salidas (iterar T)
open Reinicios CodexBArranque CodexBCuentaCatorce CodexBCuatroDescartes
open CodexBCongruenciaDelCruce
open CodexBNudoDeV (En origen)
attribute [local irreducible] T iterar peso QuinceMenos.pendientes
variable {r s t i x y b : ℕ}

def Juntos (r s : ℕ) := (peso 16 r=11 ↔ peso 16 s=11) ∧
    (emite r ↔ emite s) ∧ (Admite r ↔ Admite s)

theorem simetria (h : Juntos r s) : Juntos s r := ⟨h.1.symm,h.2.1.symm,h.2.2.symm⟩

theorem esquina (h : x ≡ y [MOD 2^(16+b)]) :
    x ≡ y [MOD 65536] ∧ iterar 16 x ≡ iterar 16 y [MOD 2^b] := by
  rw [pow_add,show 2^16=65536 by decide] at h
  have e : x%65536=y%65536 := Nat.ModEq.of_mul_right _ h
  have u := (alzar 16 (x%65536) (x/65536)).1
  have v := (alzar 16 (y%65536) (y/65536)).1
  rw [show 2^16=65536 by decide,Nat.mod_add_div,e] at u
  rw [show 2^16=65536 by decide,Nat.mod_add_div] at v
  have f : x/65536 ≡ y/65536 [MOD 2^b] := by
    apply Nat.ModEq.mul_left_cancel' (by decide : 65536≠0)
    apply Nat.ModEq.add_left_cancel' (x%65536)
    rw [Nat.mod_add_div,e,Nat.mod_add_div]
    exact h
  exact ⟨e,by rw [u,v];exact (f.mul_left _).add_left _⟩

theorem cabecera (p : En r x) (q : En s y) (h : x ≡ y [MOD 65536]) :
    r%65536=s%65536 := by
  have f := p.2
  have g := q.2
  rw [Nat.ModEq] at h
  omega

theorem primera (e : r%65536=s%65536) :
    peso 16 r=peso 16 s ∧ peso 14 r=peso 14 s := by
  have a (n : ℕ) : peso 16 n=peso 16 (n%65536) := by
    have f := (alzar 16 (n%65536) (n/65536)).2
    rwa [show 2^16=65536 by decide,Nat.mod_add_div] at f
  have d (n : ℕ) : peso 14 n=peso 14 (n%65536) := by
    have f := (alzar 14 (n%65536) (4*(n/65536))).2
    rwa [←mul_assoc,show 2^14*4=65536 by decide,Nat.mod_add_div] at f
  rw [a r,a s,d r,d s,e];exact ⟨rfl,rfl⟩

theorem emision (e : r%65536=s%65536) : emite r ↔ emite s := by
  have a (n : ℕ) (l : 10≤peso 14 n) : iterar 14 n%108=iterar 14 (n%65536)%108 := by
    have f := alzar 14 (n%65536) (4*(n/65536))
    rw [←mul_assoc,show 2^14*4=65536 by decide,Nat.mod_add_div] at f
    rw [f.2] at l
    obtain ⟨k,h⟩ := Nat.exists_eq_add_of_le (show 3≤peso 14 (n%65536) by omega)
    rw [f.1,h,pow_add,show 3^3=27 by decide,show 27*3^k*(4*(n/65536))=108*(3^k*(n/65536)) by ring,
      Nat.add_mul_mod_self_left]
  have g := (primera e).2
  rw [emite,emite]
  by_cases l : 10≤peso 14 s
  · rw [a r (by omega),a s l,e,g]
  simp [g,l]

theorem resto (p : Padre r) : iterar 16 r%729=iterar 16 (r%65536)%729 := by
  have f := alzar 16 (r%65536) (r/65536)
  rw [show 2^16=65536 by decide,Nat.mod_add_div] at f
  have l := (CodexBCincoPuertas.ancho (CodexBNudoDeV.dentro p 0)).1
  obtain ⟨k,h⟩ := Nat.exists_eq_add_of_le (show 6≤peso 16 (r%65536) by have := f.2;omega)
  rw [f.1,h,pow_add,mul_assoc,show 3^6=729 by decide,Nat.add_mul_mod_self_left]

theorem lleva (p : Padre r) (q : Padre s) (e : r%65536=s%65536) :
    Admite r → Admite s := by
  rintro ⟨a,_,g,h,i,u,j⟩
  have b := resto p
  rw [e,←resto q] at b
  have z := (primera e).1
  refine ⟨a,q,g,h,?_,by rwa [←z],by rwa [←z]⟩
  rw [encaja,←show 4*iterar 16 r%(coef a*9)=4*iterar 16 s%(coef a*9) by
    unfold coef;split <;> omega]
  exact i

theorem copia (p : En r x) (q : En s y) (h : x ≡ y [MOD 65536]) : Juntos r s := by
  have e := cabecera p q h
  exact ⟨by rw [(primera e).1],emision e,lleva p.1 q.1 e,lleva q.1 p.1 e.symm⟩

end CodexBProyeccionBinaria
#print axioms CodexBProyeccionBinaria.esquina
#print axioms CodexBProyeccionBinaria.emision
#print axioms CodexBProyeccionBinaria.copia
