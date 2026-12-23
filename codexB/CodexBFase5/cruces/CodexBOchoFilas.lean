import CodexBCincoLetras

/- Codex B · R182. Toda V con dos entradas unitarias tiene una
   de las ocho posiciones iniciales. Las salidas se obtienen
   trasladando una sola instancia de cada fila. -/
namespace CodexBOchoFilas
open Salidas (iterar T)
open Reinicios (peso alzar)
open CodexBTodasLasUniones (Sitio)
open CodexBCincoLetras
variable {x z y n i : ℕ} {f : Fila}
set_option maxHeartbeats 3000000
set_option maxRecDepth 20000

def largo (z : ℕ) := (tabla (fila z)).pasos
def impares (z : ℕ) := (tabla (fila z)).unos
noncomputable def U (z : ℕ) := iterar (largo z) z
instance (z : ℕ) : Decidable (Sitio z) := by unfold Sitio;infer_instance

theorem concreta (f : Fila) (n : ℕ) :
    fila (inicio f n)=f ∧ lee (inicio f n)=(tabla f).letra ∧ Sitio (inicio f n) := by
  cases f <;> norm_num [inicio,tabla,fila,lee,Sitio] <;> split_ifs <;> simp <;> omega

theorem modulos (f : Fila) (n : ℕ) :
    fin f n%9=(tabla f).fin ∧ Sitio (fin f n) := by
  cases f <;> norm_num [fin,tabla,Sitio] <;> omega

theorem local144 (h : x%144=y%144) : fila x=fila y := by
  unfold fila
  rw [show x%9=y%9 by omega,show x%2=y%2 by omega,show x%4=y%4 by omega,
    show x%8=y%8 by omega,show x%16=y%16 by omega]

theorem origen (p : Sitio z) : z = inicio (fila z) (z/(9*2^largo z)) := by
  have c : ∀ r : Fin 144, Sitio r.val →
      r.val%(9*2^largo r.val)=(tabla (fila r.val)).base := by decide +kernel
  have a : Sitio (z%144) := by unfold Sitio at *;omega
  have b := c ⟨z%144,Nat.mod_lt _ (by decide)⟩ a
  have t : 9*2^largo z∣144 := by
    have k : ∀ f : Fila, 9*2^(tabla f).pasos∣144 := by decide +kernel
    exact k _
  change z%144%(9*2^largo (z%144))=(tabla (fila (z%144))).base at b
  unfold largo at t
  rw [largo,local144 (show z%144%144=z%144 by omega),Nat.mod_mod_of_dvd _ t] at b
  rw [inicio,←b]
  exact (Nat.mod_add_div _ _).symm

theorem base (f : Fila) :
    iterar (tabla f).pasos (tabla f).base=(tabla f).llegada ∧
    peso (tabla f).pasos (tabla f).base=(tabla f).unos ∧
    (∀ i : Fin 4, 0 < i.val → i.val<(tabla f).pasos → ¬Sitio (iterar i.val (tabla f).base)) := by
  cases f <;> decide +kernel

attribute [local irreducible] T iterar peso QuinceMenos.pendientes

theorem avanza (f : Fila) (n : ℕ) :
    U (inicio f n)=fin f n ∧ peso (largo (inicio f n)) (inicio f n)=(tabla f).unos := by
  have e : inicio f n=(tabla f).base+2^(tabla f).pasos*(9*n) := by unfold inicio;ring
  rw [U,largo,(concreta f n).1,e,(alzar _ _ _).1,(alzar _ _ _).2,(base f).1,(base f).2.1,fin]
  exact ⟨by ring,rfl⟩

theorem intermedia (f : Fila) (n : ℕ) (a : 0 < i) (b : i<(tabla f).pasos) :
    ¬Sitio (iterar i (inicio f n)) := by
  have h : (tabla f).pasos≤4 := (cotas f).2.1
  have c := (base f).2.2 ⟨i,by omega⟩ a b
  have e : inicio f n=(tabla f).base+2^i*(9*(2^((tabla f).pasos-i)*n)) := by
    unfold inicio
    conv_lhs => rw [←Nat.add_sub_of_le b.le,pow_add]
    ring
  have t : iterar i (inicio f n)%9 = iterar i (tabla f).base%9 := by
    rw [e,(alzar _ _ _).1,mul_left_comm (3^_) 9,Nat.add_mul_mod_self_left]
  rw [Sitio,t]
  exact c

end CodexBOchoFilas
#print axioms CodexBOchoFilas.concreta
#print axioms CodexBOchoFilas.modulos
#print axioms CodexBOchoFilas.origen
#print axioms CodexBOchoFilas.base
#print axioms CodexBOchoFilas.avanza
#print axioms CodexBOchoFilas.intermedia
