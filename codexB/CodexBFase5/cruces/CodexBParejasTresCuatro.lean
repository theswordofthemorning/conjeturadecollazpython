import CodexBBorrarDosFechas

/- Codex B · Dos progresiones en razón 3 a 4. Comparten cola por
   construcción. Igualar su fecha, o su fila, equivale a Collatz. -/
namespace CodexBParejasTresCuatro
open Salidas (T iterar sumar)
open Reinicios (peso alzar)
open CodexBEncuentroDieciseis (viajero grande continua)
open IgualdadIdentitaria (Identicos Collatz)
open CodexBCartografia
open CodexBIgualdadDeFilas (coincide mismaFila)
open CodexBBorrarDosFechas (mismaFecha)
attribute [local irreducible] T iterar peso QuinceMenos.pendientes
variable {a d z x y M n i : ℕ}
set_option maxHeartbeats 1600000

def base (a d : ℕ) := iterar d a=1 ∨ iterar d a=2
def par (a D n : ℕ) := a+3*D*n
def otro (a D n : ℕ) := a+4*D*n

theorem dos (q : z=1 ∨ z=2) (n : ℕ) :
    iterar 2 (z+4*n)=z+3*n ∧ peso 2 (z+4*n)=1 := by
  rw [iterar,iterar,iterar,peso,peso,peso]
  unfold T
  rcases q with rfl|rfl <;> split_ifs <;> omega

theorem alinea (p : base a d) (M n : ℕ) :
    anota (otro a (2^d*M) n) (d+2) (par a (2^d*M) n) d (2,1) := by
  have g := dos p (3^peso d a*M*n)
  have l (c : ℕ) :
      iterar d (a+c*(2^d*M)*n) = iterar d a+c*(3^peso d a*M*n) ∧
      peso d (a+c*(2^d*M)*n)=peso d a := by
    rw [show a+c*(2^d*M)*n=a+2^d*(c*M*n) by ring,(alzar _ _ _).1,(alzar _ _ _).2]
    exact ⟨by ring,rfl⟩
  unfold anota par otro marca
  rw [sumar,Cota.sumaPeso,(l 4).1,(l 4).2,(l 3).1,(l 3).2,g.1,g.2]
  refine ⟨rfl,?_⟩
  ext <;> simp

theorem por_fecha (p : base a d) (h : 0<a) (t : 0<M) :
    Collatz ↔ ∀ n, mismaFecha (par a (2^d*M) n) (otro a (2^d*M) n) := by
  rw [CodexBBorrarDosFechas.universal h (show 0<3*(2^d*M) by positivity)]
  exact forall_congr' fun n=>(CodexBBorrarDosFechas.exacta
    (by unfold par;omega) (alinea p M n)).1.symm

theorem por_peso (p : base a d) (h : 0<a) (t : 0<M) :
    Collatz ↔ ∀ n, coincide (par a (2^d*M) n) (otro a (2^d*M) n) := by
  rw [CodexBBorrarDosFechas.universal h (show 0<3*(2^d*M) by positivity)]
  exact forall_congr' fun n=>(CodexBBorrarDosFechas.exacta
    (by unfold par;omega) (alinea p M n)).2.symm

theorem parientes (r : viajero a) (g : 589824 ∣ 2^d*M) (c n : ℕ) :
    viajero (a+c*(2^d*M)*n) := by
  obtain ⟨u,e⟩ := g
  rw [e,show a+c*(589824*u)*n=a+589824*(c*u*n) by ring]
  unfold viajero
  rw [Nat.add_mul_mod_self_left]
  exact r

theorem por_fila (p : base a d) (r : viajero a) (t : 0<M) (g : 589824 ∣ 2^d*M) :
    Collatz ↔ ∀ n, mismaFila (par a (2^d*M) n) (otro a (2^d*M) n) := by
  rw [por_peso p (by have := grande r;omega) t]
  exact forall_congr' fun n=>(CodexBIgualdadDeFilas.exacta
    (parientes r g 3 n) (parientes r g 4 n)).symm

theorem natural : Collatz ↔ ∀ n, ∃ i, iterar i (1+3*n) = iterar i (1+4*n) := by
  simpa [mismaFecha,par,otro] using por_fecha (a:=1) (d:=0) (M:=1)
    (.inl (by rw [iterar])) (by decide) (by decide)

theorem en159 : Collatz ↔ ∀ n,
    mismaFila (159+589824*(3*2^19*n)) (159+589824*(4*2^19*n)) := by
  have u := por_fila (a:=159) (d:=35) (M:=9)
    (.inr CodexBSumidero159.datos.2.2.1) CodexBSumidero159.datos.1
    (by decide) (by decide)
  rw [u]
  apply forall_congr'
  intro n
  unfold par otro
  ring_nf

end CodexBParejasTresCuatro
#print axioms CodexBParejasTresCuatro.dos
#print axioms CodexBParejasTresCuatro.alinea
#print axioms CodexBParejasTresCuatro.por_fecha
#print axioms CodexBParejasTresCuatro.por_peso
#print axioms CodexBParejasTresCuatro.parientes
#print axioms CodexBParejasTresCuatro.por_fila
#print axioms CodexBParejasTresCuatro.natural
#print axioms CodexBParejasTresCuatro.en159
