import DensidadAlta

/-!
  Seis valores de la garantía a altura 46. La medida usa todos
  los parámetros antes de condicionar por el signo.
-/
namespace TablaAlta
open Salidas SegundaVuelta Reinicios

variable {w a b u s n y : ℕ} {r : Bool}

theorem escala (hu : 0<u) (a b : ℕ) :
    valor (a*u) (b*u) true=valor a b true := by
  simp only [valor,ite_true,par,← mul_assoc,mul_lt_mul_iff_left₀ hu]

theorem normaliza (hs : s≤1) (w u : ℕ) :
    cargaSigno (3^w*u) s=3^(w+s)*u := by
  rcases show s=0 ∨ s=1 from by omega with rfl|rfl
  · simp [cargaSigno]
  · simp only [cargaSigno,one_ne_zero,ite_false,pow_succ]
    ring

def puntos (v : ℕ) (r : Bool) :=
  if v=31 then (if r then 95 else 192)
  else if v=32 then (if r then 88 else 80)
  else 80

theorem seis (v : ℕ) (h : 31≤v) (r : Bool) :
    (if r then pendiente (3^v) (2^46) else 16*valor (3^v) (2*2^46) true)=puntos v r := by
  rcases show v=31 ∨ v=32 ∨ 33≤v by omega with rfl|rfl|hg
  · cases r <;> decide +kernel
  · cases r <;> decide +kernel
  have he : 3^33≤(3:ℕ)^v := Nat.pow_le_pow_right (by decide) hg
  have ha : 8*(4*2^46) ≤ 3^v := le_trans (by decide +kernel) he
  rw [show puntos v r=80 by simp [puntos,show v≠31 by omega,show v≠32 by omega]]
  cases r
  · simp only [Bool.false_eq_true,ite_false]
    rw [alto (by omega)]
  · simp only [ite_true,pendiente]
    rw [alto ha,alto (by omega),alto (by omega),alto (by omega)]

theorem estados (hu : 0<u) (hs : s≤1) (hw : 31≤w+s) (r : Bool) :
    valida (3^w*u) (2^46*u) s r ∧
    saldo (3^w*u) (2^46*u) s r=puntos (w+s) r := by
  constructor
  · refine ⟨hs,by positivity,?_⟩
    rw [normaliza hs,←mul_assoc]
    apply Nat.mul_le_mul_right
    exact le_trans (b:=3^31) (by cases r <;> decide +kernel) (Nat.pow_le_pow_right (by decide) hw)
  · simp only [saldo,normaliza hs,pendiente,←mul_assoc,escala hu]
    exact seis _ hw r

def Alta46 (n u s t : ℕ) :=
  let N := n+2^46*u*t
  TrasCorte.Signo (iterar 46 N) s ∧ (∃ k, Uno N (iterar 46 N) k) ∧ Socio N

theorem paso46 (hu : u%2=1) (ht : u%3=0) (hs : s≤1) (hw : 31≤peso 46 n+s)
    (hr : iterar 46 n%3=resto r) :
    Densidad (Alta46 n u s) (puntos (peso 46 n+s) r) 928 := by
  have ho : (3^peso 46 n*u)%2=1 := by rw [Nat.mul_mod,hu];norm_num [Nat.pow_mod]
  have ha : (3^peso 46 n*u)%3=0 := by rw [Nat.mul_mod,ht,mul_zero,Nat.zero_mod]
  have hb : 2^46*u%2=0 := by rw [Nat.mul_mod];norm_num
  obtain ⟨hv,he⟩ := estados (by omega : 0<u) hs hw r
  have h := densidad n hv ha ho hb hr
  have eq : Alta46 n u s = Logro (3^peso 46 n*u) (2^46*u) n (iterar 46 n) s := by
    funext t
    have ht' : iterar 46 (n+2^46*u*t)=iterar 46 n+3^peso 46 n*u*t := by
      rw [mul_assoc,(alzar 46 n (u*t)).1,mul_assoc]
    apply propext
    simp only [Alta46,Logro,ht']
    constructor
    · exact fun H => ⟨H.1,H.2.1⟩
    · rintro ⟨H,k,hk⟩
      exact ⟨H,⟨k,hk⟩,hk.desde 46 ht'⟩
  rw [eq,←he]
  exact h

#print axioms estados
#print axioms paso46
end TablaAlta
