import CodexBUnDigitoEnTresFechas

/- Codex B · R398. La palabra de paridades 100 o 010 según la letra de origen se lee sobre T sin modificar su definición. -/
namespace CodexBLaPalabraDeUnImpar
open CodexBPrimerasPosicionesDeUnTexto (Igual recorta)
open CodexBDosVentanasQueSeDesplazan (suma traslada)
open CodexBElRelojDeLasParidades (bits valor valoracion Distintos paridad)
open CodexBUnaSolaParejaAdelanta (Primera hasta par anticipa)
open CodexBUnBitDecideLaPareja (Coincide nueva)
open Salidas (iterar sumar T)
open Reinicios (peso alzar)
open CodexBVisita (paso)
open CodexBCopiasEnProgresion (positivo)
open CodexBDosBloquesDeParidad (Iguales criterio)
open IgualdadIdentitaria (Identicos LlegaA1 Collatz llega_a_1_iff)
open CodexBUnDigitoEnTresFechas (tinta Lee Admite Siempre separa cero uno parte prolonga abre corta prueba unico)
attribute [local irreducible] Salidas.T Salidas.iterar Reinicios.peso QuinceMenos.pendientes
variable {x y z i j k m n a b h d t u v w N H L : ℕ} {p q r s f g c A B M : ℤ}
set_option maxHeartbeats 2500000

def Bloque (b y : ℕ) :=
  y%2=1-b ∧ T y%2=b ∧ T (T y)%2=0

def Triples (x y n : ℕ) :=
  ∀ i<n, Bloque (bits x i) (iterar (3*i) y)

def traslada (y : ℕ) : ℤ := 5*(y:ℤ)-1

theorem digito : Bloque (x%2) y ↔ (8:ℤ) ∣ 3*traslada y+5*↑(x%2) := by
  unfold Bloque traslada T
  split_ifs <;> omega

theorem valor (e : Bloque (x%2) y) :
    Lee x 5 (traslada y) 1 (traslada (iterar 3 y)) := by
  rw [uno]
  unfold Bloque at e
  simp only [iterar,traslada,T] at e ⊢
  split_ifs at * <;> omega

theorem nada (x y : ℕ) : Triples x y 0 := by intro i e;omega

theorem siguiente : Triples x y (n+1) ↔
    Bloque (x%2) y ∧ Triples (T x) (iterar 3 y) n := by
  have w (i : ℕ) :
      Bloque (bits x (i+1)) (iterar (3*(i+1)) y) ↔
      Bloque (bits (T x) i) (iterar (3*i) (iterar 3 y)) := by
    rw [bits,iterar,show 3*(i+1)=3+3*i by omega,sumar]
    rfl
  constructor
  · intro t
    refine ⟨by simpa [bits,iterar] using t 0 (by omega),fun i h=>(w i).mp (t _ (by omega))⟩
  rintro ⟨g,t⟩ (_|i) h
  · simpa [bits,iterar] using g
  exact (w i).mpr (t i (by omega))

theorem certifica (e : Triples x y n) :
    Lee x 5 (traslada y) n (traslada (iterar (3*n) y)) := by
  induction n generalizing x y with
  | zero => simp [cero,iterar]
  | succ n ih =>
    obtain ⟨g,h⟩ := siguiente.mp e
    have u := ih h
    rw [show 3*(n+1)=3+3*n by omega,sumar,add_comm n]
    exact prolonga (valor g) (by simpa [iterar] using u)

theorem equivale : Triples x y n ↔ Admite x 5 (traslada y) n := by
  refine ⟨fun e=>⟨_,certifica e⟩,?_⟩
  induction n generalizing x y with
  | zero => exact fun _=>nada x y
  | succ n ih =>
    rw [add_comm n]
    rintro ⟨s,h⟩
    obtain ⟨r,u,v⟩ := abre h
    have g := digito.mpr ⟨r,(uno.mp u).symm⟩
    have := unico u (valor g)
    subst r
    rw [add_comm 1,siguiente]
    exact ⟨g,ih ⟨s,by simpa [iterar] using v⟩⟩

end CodexBLaPalabraDeUnImpar
#print axioms CodexBLaPalabraDeUnImpar.digito
#print axioms CodexBLaPalabraDeUnImpar.valor
#print axioms CodexBLaPalabraDeUnImpar.nada
#print axioms CodexBLaPalabraDeUnImpar.siguiente
#print axioms CodexBLaPalabraDeUnImpar.certifica
#print axioms CodexBLaPalabraDeUnImpar.equivale
