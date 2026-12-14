/- Pares 10 frente a 01 a distancia veinte, con dieciocho unos después de cada par. -/
import FraccionInterior
import ParesOnce
namespace Camaleonas
open Salidas TresUnos

def colaVeinte (s : Bool) : Nat → Palabra
  | 0 => []
  | m+1 => (s::(!s)::List.replicate 18 true) ++ colaVeinte s m

theorem datos_cola (s : Bool) (m : Nat) :
    (colaVeinte s m).length=20*m ∧ (colaVeinte s m).count true=19*m := by
  induction m with
  | zero => simp [colaVeinte]
  | succ m ih =>
    rw [colaVeinte,List.length_append,List.count_append,ih.1,ih.2]
    cases s <;> simp <;> omega

def numerador20 := 3^18
def denominador20 := 3^19-2^20

theorem conserva_cola (m : Nat) :
    Traslada denominador20 numerador20 numerador20 (colaVeinte true m) (colaVeinte false m) := by
  induction m with
  | zero => decide
  | succ m ih =>
    rw [colaVeinte,colaVeinte]
    apply unir_traslados _ ih
    decide +kernel

def iniciales (h p : Nat) := (h-p-h/20+17)/18

def Condiciones20 (h p n m f : Nat) :=
  20*(n+m)≤h ∧ h<20*(n+m)+20 ∧ 0<m ∧ f≤20*n ∧
  5*(31+2)+3*(20*n)<5*(20*m) ∧
  5*(h-(20*n+20*m)+(31+1+2*f)+0)≤2*h ∧
  f+19*m+(h-20*(n+m))=p

theorem ajustar_veinte {u q k : Nat} (hf : FilaDePeso u q) (hk : 0<k) :
    let h := u*k/2
    let p := q*k/2
    let n := iniciales h p
    h≥p+h/20 ∧ n<h/20 ∧ h-p-h/20≤18*n ∧
      Condiciones20 h p n (h/20-n) (19*n-(h-p-h/20)) := by
  dsimp only [iniciales,Condiciones20]
  by_cases hk₂ : k≤2
  · have : k=1 ∨ k=2 := by omega
    rcases this with rfl|rfl <;> rcases hf with (⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩) <;> decide +kernel
  rcases hf with (⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩) <;> omega

def CadaVeinte (j Q x : Nat) :=
  ∃ n m f, Condiciones20 (j/2) (Q/2) n m f ∧
    peso (j/2) x = Q/2 ∧ peso (20*n) x≤f ∧ peso (20*n) (iterar (j/2) x)≤f ∧
    bits (20*m) (iterar (20*n) x)=colaVeinte true m ∧
    bits (20*m) (iterar (20*n) (iterar (j/2) x))=colaVeinte false m

theorem cola_interior {j x : Nat} (hc : CadaVeinte j (peso j x) x) : Interior j x := by
  obtain ⟨n,m,f,hu,he,hp,hq,h₁,h₂⟩ := hc
  have ht := conserva_cola m
  rw [←h₁,←h₂] at ht
  unfold Condiciones20 at hu
  exact ⟨20*n,20*m,31,0,f,by omega,by omega,hp,hq,by omega,by omega,
    separador_traslado (by decide) (by decide) (by decide) (by decide) ht⟩

theorem cada_veinte_desde_uno {u q k x : Nat} (hf : FilaDePeso u q) (hk : 0<k)
    (hx : 0<x) (hp : peso (u*k) x=q*k) (hc : CadaVeinte (u*k) (q*k) x) :
    (2^u*q^q*(u-q)^(u-q))^k ≤ x*(u^u)^k := by
  rw [←hp] at hc
  exact interior_desde_uno hf hk hx hp (cola_interior hc)

#print axioms conserva_cola
#print axioms ajustar_veinte
#print axioms cada_veinte_desde_uno
end Camaleonas
