import CodexBPalabrasDeCincoLetras

/- Codex B · R185. La tabla de cinco letras no tiene
   restricciones ocultas de longitud finita. La congruencia
   resuelve el pegado hacia atrás una fila por vez. -/
namespace CodexBAlfabetoCompleto
open CodexBTodasLasUniones (Sitio)
open CodexBCincoLetras
open CodexBOchoFilas (U)
open CodexBPalabrasDeCincoLetras (Dibujo uniforme)
open CodexBRetornoDeLetras (sitio legal)
attribute [local irreducible] Salidas.T Salidas.iterar Reinicios.peso QuinceMenos.pendientes
variable {x y n m : ℕ} {f : Fila}
set_option maxHeartbeats 1450000

def muestra : Letra → ℕ
  | .A => 2
  | .B => 20
  | .C => 56
  | .D => 17
  | .E => 8

theorem ultima (a : Letra) : Sitio (muestra a) ∧ lee (muestra a)=a := by
  cases a <;> decide +kernel

theorem ajusta (e : (tabla f).fin=y%9) (k : ℕ) :
    ∃ b, fin f b ≡ y [MOD 9*2^k] := by
  have t : (tabla f).llegada%9=y%9 := by
    simpa only [fin,mul_zero,add_zero] using (CodexBOchoFilas.modulos f 0).1.trans e
  obtain ⟨b,j,h⟩ := CodexBUnTextoLibre.cruza ((tabla f).llegada/9) (tabla f).unos (y/9) k
  refine ⟨b,?_⟩
  have a : fin f b=y+9*2^k*j := by
    calc
      _ = (tabla f).llegada%9+9*((tabla f).llegada/9+3^(tabla f).unos*b) := by
        rw [mul_add,←add_assoc,Nat.mod_add_div,fin,mul_assoc]
      _ = _ := by rw [t,h,mul_add,←add_assoc,Nat.mod_add_div,mul_assoc]
  rw [a]
  exact Nat.add_mul_mod_self_left _ _ _

theorem pega (p : Sitio y) (e : (tabla f).fin=tipo (lee y)) (n : ℕ) :
    ∃ z, Sitio z ∧ fila z=f ∧ lee z=(tabla f).letra ∧ Dibujo y (U z) n := by
  obtain ⟨b,g⟩ := ajusta (e.trans (de_sitio p)) (4*n+3)
  obtain ⟨t,u,v⟩ := CodexBOchoFilas.concreta f b
  refine ⟨_,v,t,u,uniforme p ?_⟩
  rw [(CodexBOchoFilas.avanza f b).1]
  exact g.symm

def Lee (a : ℕ → Letra) (n x : ℕ) := ∀ i≤n, lee (U^[i] x)=a i
def Admisible (a : ℕ → Letra) (n : ℕ) := ∀ i<n, admite (a i) (a (i+1))

theorem existe (a : ℕ → Letra) (n : ℕ) :
    Admisible a n ↔ ∃ z, Sitio z ∧ Lee a n z := by
  constructor
  · induction n generalizing a with
    | zero =>
      exact fun _=>⟨_,(ultima (a 0)).1,fun i l=>by rw [show i=0 by omega];exact (ultima _).2⟩
    | succ n ih =>
      intro h
      obtain ⟨y,p,t⟩ := ih (fun i=>a (i+1)) (fun i l=>h _ (by omega : i+1<n+1))
      obtain ⟨f,u,e⟩ := (permitida ..).mp (h 0 (by omega))
      have v : lee y=a 1 := t 0 (by omega)
      obtain ⟨z,q,_,k,r⟩ := pega p (e.trans (congrArg tipo v.symm)) n
      refine ⟨z,q,?_⟩
      rintro (_|i) l
      · exact k.trans u
      rw [Function.iterate_succ_apply]
      exact (r i (by omega)).symm.trans (t i (by omega))
  rintro ⟨z,p,t⟩ i l
  rw [←t i l.le,←t (i+1) l,Function.iterate_succ_apply']
  exact legal (CodexBPalabrasDeCincoLetras.mantiene p i)

theorem tantos (p : Sitio x) (n b : ℕ) :
    Sitio (x+9*2^(4*n+3)*b) ∧ Dibujo x (x+9*2^(4*n+3)*b) n := by
  have e : x ≡ x+9*2^(4*n+3)*b [MOD 9*2^(4*n+3)] :=
    Eq.symm (Nat.add_mul_mod_self_left _ _ _)
  have a : x%9=(x+9*2^(4*n+3)*b)%9 := e.of_mul_right _
  exact ⟨by rw [Sitio,←a];exact p,uniforme p e⟩

end CodexBAlfabetoCompleto
#print axioms CodexBAlfabetoCompleto.ultima
#print axioms CodexBAlfabetoCompleto.ajusta
#print axioms CodexBAlfabetoCompleto.pega
#print axioms CodexBAlfabetoCompleto.existe
#print axioms CodexBAlfabetoCompleto.tantos
