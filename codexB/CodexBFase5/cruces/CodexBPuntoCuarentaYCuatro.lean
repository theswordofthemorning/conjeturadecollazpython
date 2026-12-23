import CodexBFiltroCuarentaYCuatro

/- Codex B · Ningún viajero de los 6800 padres llega a z
   en las fechas 0 a 43. El punto de empalme es la fecha 16. -/
namespace CodexBPuntoCuarentaYCuatro
open Salidas (T iterar sumar)
open Reinicios (peso)
open CodexBEncuentroDieciseis (viajero en)
open CodexBFiltroCuarentaYCuatro
open CodexBCorteDeLaRed (libre)
attribute [local irreducible] T iterar peso QuinceMenos.pendientes marcaR indica
variable {x y d i r : ℕ}

theorem retrocede (a : antes d x=true) (l : i≤d) (h : iterar i y=x) :
    marcaR y=true := by
  induction d generalizing i x with
  | zero =>
    rw [show i=0 by omega,iterar] at h
    rwa [←h,antes] at a
  | succ d ih =>
    rw [antes,Bool.and_eq_true,Bool.and_eq_true] at a
    cases i with
    | zero =>
      rw [iterar] at h
      exact h.symm ▸ a.1.1
    | succ i =>
      rw [sumar,iterar,iterar,T] at h
      split at h
      · exact ih a.1.2 (by omega : i≤d) (by omega)
      have u : x%3=2 := by omega
      have b := a.2
      rw [u] at b
      exact ih (x:=(2*x-1)/3) b (by omega : i≤d) (by omega)

theorem avanza (a : luego d x=true) (l : i≤d) : marcaR (iterar i x)=true := by
  induction d generalizing i x with
  | zero =>
    rw [show i=0 by omega,iterar]
    exact a
  | succ d ih =>
    rw [luego,Bool.and_eq_true] at a
    cases i with
    | zero => rw [iterar];exact a.1
    | succ i => rw [iterar];exact ih a.2 (by omega)

theorem saca (h : iterar i y=z) (l : i<44) : marcaR (iterar 16 y)=true := by
  rcases le_total 16 i with u|u
  · obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le u
    rw [sumar] at h
    exact retrocede inverso (by omega : j≤27) h
  obtain ⟨j,e⟩ := Nat.exists_eq_add_of_le u
  rw [e,sumar,h]
  exact avanza directo (by omega)

theorem negativo (p : viajero x) : marcaR (iterar 16 x)=false := by
  let r := x%589824
  have f := List.all_eq_true.mp padres r p
  have u : 11≤peso 16 r := (CodexBCincoPuertas.ancho (en p)).1
  simp only [descarta,marcaR,Bool.and_eq_true,Bool.not_eq_true',Bool.or_eq_true,bne_iff_ne] at f
  have t : iterar 16 x ≡ iterar 16 r [MOD 3^(2+peso 16 r)] :=
    (CodexBResiduoTrazo.expresa (J:=16) (K:=2) (Nat.mod_lt x (by decide)) rfl).2
  by_cases l : peso 16 r=11
  · have h := f.2.resolve_left (not_not.mpr l)
    rw [l] at t
    change iterar 16 x%1594323 = iterar 16 r%1594323 at t
    have : iterar 16 x%4782969 = iterar 16 r%4782969 ∨
           iterar 16 x%4782969=(iterar 16 r+1594323)%4782969 ∨
           iterar 16 x%4782969=(iterar 16 r+3188646)%4782969 := by omega
    rcases this with a|a|a
    · rw [marcaR,a];exact f.1
    · rw [marcaR,a];exact h.1
    · rw [marcaR,a];exact h.2
  have g : iterar 16 x%4782969 = iterar 16 r%4782969 :=
    t.of_dvd (pow_dvd_pow 3 (by omega : 14≤2+peso 16 r))
  rw [marcaR,g];exact f.1

theorem no_antes : libre 44 z := by
  intro x p i h
  by_contra! l
  exact Bool.false_ne_true ((negativo p).symm.trans (saca h l))

end CodexBPuntoCuarentaYCuatro
#print axioms CodexBPuntoCuarentaYCuatro.no_antes
