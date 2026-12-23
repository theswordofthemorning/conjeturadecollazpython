import CodexBRetornoDeLetras

/- Codex B · R184. Cada fila consume de uno a cuatro bits.
   En el parámetro de salida un factor impar preserva todos
   los bits que aún faltan por leer. -/
namespace CodexBComparaDosSitios
open CodexBTodasLasUniones (Sitio)
open CodexBCincoLetras
open CodexBOchoFilas
open CodexBRetornoDeLetras (datos sitio)
attribute [local irreducible] Salidas.T Salidas.iterar Reinicios.peso QuinceMenos.pendientes
variable {x y h m n k q d r b : ℕ}
set_option maxHeartbeats 1550000

theorem copia (f : Fila) (n : ℕ) :
    (inicio f n)%(9*2^(tabla f).pasos)=(tabla f).base := by
  rw [inicio,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt (cotas f).2.2.2.1]

theorem conoce (p : Sitio x) (e : x ≡ y [MOD 9*2^largo x]) : Sitio y ∧ fila x=fila y := by
  have a : y%(9*2^largo x)=(tabla (fila x)).base := by
    rw [←show x%(9*2^largo x)=y%(9*2^largo x) from e]
    conv_lhs => lhs;rw [origen p]
    exact copia _ _
  have b : y = inicio (fila x) (y/(9*2^largo x)) := by
    rw [inicio,←a]
    exact (Nat.mod_add_div _ _).symm
  rw [b]
  exact ⟨(concreta _ _).2.2,(concreta _ _).1.symm⟩

theorem mismo (r : x≡y [MOD 9*2^3]) : lee x=lee y := by
  have h : x%72=y%72 := r
  rw [lee,lee,show x%9=y%9 by omega,show x%4=y%4 by omega,show x%8=y%8 by omega]

theorem quita (h : 0<q) (a : Nat.Coprime d b) :
    r+q*(d*m) ≡ r+q*(d*n) [MOD q*b] ↔ m ≡ n [MOD b] := by
  constructor
  · intro t
    exact Nat.ModEq.cancel_left_of_coprime a.symm
      (Nat.ModEq.mul_left_cancel' h.ne' (Nat.ModEq.add_left_cancel' r t))
  intro t
  exact ((t.mul_left d).mul_left' q).add_left r

theorem entra (f : Fila) :
    inicio f m ≡ inicio f n [MOD 9*2^((tabla f).pasos+k)] ↔ m ≡ n [MOD 2^k] := by
  rw [inicio,inicio,pow_add,←mul_assoc 9]
  constructor
  · intro t
    exact Nat.ModEq.mul_left_cancel' (by positivity) (Nat.ModEq.add_left_cancel' _ t)
  exact fun t=>(t.mul_left' _).add_left _

theorem sale (f : Fila) :
    fin f m ≡ fin f n [MOD 9*2^k] ↔ m ≡ n [MOD 2^k] := by
  rw [fin,fin,mul_assoc 9,mul_assoc 9]
  exact quita (by decide) ((show Nat.Coprime 3 2 by decide).pow _ _)

theorem reduce (p : Sitio x) (q : Sitio y) (e : fila x=fila y) (k : ℕ) :
    x ≡ y [MOD 9*2^(largo x+k)] ↔ U x ≡ U y [MOD 9*2^k] := by
  have a := origen p
  have b := origen q
  rw [←e] at b
  change x ≡ y [MOD 9*2^((tabla (fila x)).pasos+k)] ↔ _
  conv_lhs => arg 2;rw [a]
  conv_lhs => arg 3;rw [b]
  conv_rhs => arg 2;rw [a,(avanza _ _).1]
  conv_rhs => arg 3;rw [b,(avanza _ _).1]
  rw [entra,sale]

theorem reduce_una (p : Sitio x) (e : x ≡ y [MOD 9*2^(largo x+k)]) :
    Sitio y ∧ fila x=fila y ∧ lee x=lee y ∧ U x ≡ U y [MOD 9*2^k] := by
  obtain ⟨q,f⟩ := conoce p (e.of_dvd (Nat.mul_dvd_mul_left _
    (Nat.pow_dvd_pow 2 (Nat.le_add_right _ _))))
  exact ⟨q,f,by rw [←(datos p).1,←(datos q).1,f],(reduce p q f k).mp e⟩

end CodexBComparaDosSitios
#print axioms CodexBComparaDosSitios.conoce
#print axioms CodexBComparaDosSitios.mismo
#print axioms CodexBComparaDosSitios.quita
#print axioms CodexBComparaDosSitios.entra
#print axioms CodexBComparaDosSitios.sale
#print axioms CodexBComparaDosSitios.reduce
#print axioms CodexBComparaDosSitios.reduce_una
