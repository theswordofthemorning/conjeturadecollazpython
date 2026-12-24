import CodexBAvocetasLaDistanciaDeDosVecinos

/- Codex B · R1031 · Avocetas. Si los dos destinos son divisibles por una potencia de dos mayor o igual que dos veces sus pendientes, las dos firmas ya coinciden. -/
namespace CodexBAvocetasUnaTandaComunDePares
open Salidas (T iterar sumar)
open Reinicios (peso alzar)
open CodexBAvocetasDosRazones (pocos)
open CodexBAvocetasRecortarElIndice (suelo)
attribute [local irreducible] Salidas.T Salidas.iterar Reinicios.peso

variable {a b c d e i j k l n r s t u v w x y z : ℕ}
open CodexBAvocetasLaFirmaDelSufijo (Firma Paso limite ancho impar partes elige unica sube baja)
open CodexBAvocetasQueParidadPermiteLaLlegada (unidad tres)
open CodexBAvocetasElBitQueSeAnade (nulo)
open CodexBAvocetasUnSoloVecinoImpar (divide_todo)
open CodexBAvocetasUnaAlturaDeSemillas (Racha Semillas anade todas)
variable {H W L M C D : ℕ}
open CodexBAvocetasLaDistanciaDeDosVecinos (Juntos Cerca unitario distancia)

theorem fuerza (h : D∣x) (g : D∣y) (p : x<y+D) (q : y<x+D) : x=y := by
  obtain ⟨i,rfl⟩ := h
  obtain ⟨j,rfl⟩ := g
  rw [←Nat.mul_succ] at p q
  have a := Nat.lt_of_mul_lt_mul_left p
  have b := Nat.lt_of_mul_lt_mul_left q
  rw [show i=j by omega]

theorem orden (e : Cerca x y) (t : peso d x≤peso d y) (c : 2*3^peso d y≤D)
    (h : D∣iterar d x) (g : D∣iterar d y) : Juntos d x y := by
  obtain ⟨a,r⟩ := Nat.exists_eq_add_of_le t
  have b : a+peso d x=peso d y := by omega
  obtain ⟨l,v⟩ := distancia e b
  have z := fuerza (dvd_mul_of_dvd_right h (3^a)) g (by omega) (by omega)
  have p : a=0 := by
    by_contra q
    have m := unitario (x:=y) (d:=d) (by omega)
    have n := dvd_mul_of_dvd_left (Nat.dvd_of_mod_eq_zero (tres (w:=a) (by omega))) (iterar d x)
    exact m (Nat.mod_eq_zero_of_dvd (z ▸ n))
  rw [p,pow_zero,one_mul] at z
  exact ⟨by omega,z⟩

theorem iguala (e : Cerca x y) (t : peso d x≤W) (u : peso d y≤W)
    (h : D∣iterar d x) (g : D∣iterar d y) (v : 2*3^W≤D) : Juntos d x y := by
  rcases le_total (peso d x) (peso d y) with p|p
  · have := Nat.pow_le_pow_right (by decide : 0<3) u
    exact orden e p (by omega) h g
  have := Nat.pow_le_pow_right (by decide : 0<3) t
  have z := orden ⟨e.2,e.1⟩ p (by omega) g h
  exact ⟨z.1.symm,z.2.symm⟩

end CodexBAvocetasUnaTandaComunDePares
#print axioms CodexBAvocetasUnaTandaComunDePares.fuerza
#print axioms CodexBAvocetasUnaTandaComunDePares.orden
#print axioms CodexBAvocetasUnaTandaComunDePares.iguala
