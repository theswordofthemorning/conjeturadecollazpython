import CodexBAvocetasUnaTandaComunDePares

/- Codex B · R1032 · Avocetas. Mientras dos vecinos de peso acotado no estén juntos, cada bloque suficientemente ancho consume al menos un impar entre ambos. -/
namespace CodexBAvocetasElPrecioDeNoCoincidir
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
open CodexBAvocetasUnaTandaComunDePares (iguala)

theorem suma (d k x : ℕ) : peso (d+k) x=peso d x+peso k (iterar d x) := by
  induction d generalizing x with
  | zero => simp [peso,iterar]
  | succ d ih => rw [Nat.succ_add,peso,ih,←add_assoc,←peso,iterar]

theorem menor (v : d≤k) (x : ℕ) : peso d x≤peso k x := by
  obtain ⟨l,rfl⟩ := Nat.exists_eq_add_of_le v
  rw [suma]
  omega

theorem conserva (v : d≤k) (t : Juntos d x y) : Juntos k x y := by
  obtain ⟨l,rfl⟩ := Nat.exists_eq_add_of_le v
  unfold Juntos
  rw [suma,suma d l y,sumar,sumar d l y,t.1,t.2]
  exact ⟨rfl,rfl⟩

theorem divide (v : peso (d+k) x=peso d x) : 2^k∣iterar d x := by
  rw [suma] at v
  exact ⟨_,(divide_todo (d:=k) (x:=iterar d x) (by omega)).symm⟩

theorem paga (e : Cerca x y) (t : peso (d+k) x≤W) (u : peso (d+k) y≤W)
    (v : 2*3^W≤2^k) (p : ¬Juntos (d+k) x y) :
    peso d x+peso d y+1≤peso (d+k) x+peso (d+k) y := by
  have l : d≤d+k := by omega
  have a := menor l x
  have b := menor l y
  by_contra! h
  apply p
  exact conserva l (iguala e (a.trans t) (b.trans u)
    (divide (by omega : peso (d+k) x=peso d x))
    (divide (by omega : peso (d+k) y=peso d y)) v)

theorem varios (e : Cerca x y) (t : peso (n*k) x≤W) (u : peso (n*k) y≤W)
    (v : 2*3^W≤2^k) (p : ¬Juntos (n*k) x y) :
    n≤peso (n*k) x+peso (n*k) y := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [Nat.succ_mul] at t u p ⊢
    have l : n*k≤n*k+k := by omega
    have q := ih ((menor l x).trans t) ((menor l y).trans u) (fun h=>p (conserva l h))
    have a := paga e t u v p
    omega

end CodexBAvocetasElPrecioDeNoCoincidir
#print axioms CodexBAvocetasElPrecioDeNoCoincidir.suma
#print axioms CodexBAvocetasElPrecioDeNoCoincidir.menor
#print axioms CodexBAvocetasElPrecioDeNoCoincidir.conserva
#print axioms CodexBAvocetasElPrecioDeNoCoincidir.divide
#print axioms CodexBAvocetasElPrecioDeNoCoincidir.paga
#print axioms CodexBAvocetasElPrecioDeNoCoincidir.varios
