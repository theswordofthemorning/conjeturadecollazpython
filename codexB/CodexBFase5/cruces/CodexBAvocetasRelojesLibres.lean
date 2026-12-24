import CodexBAvocetasLaParejaQueFalla

/- Codex B · R668 · Avocetas. En una visita a uno y con al menos dos impares, dejar libres los relojes hasta d más cuatro no añade ninguna pareja. -/
namespace CodexBAvocetasRelojesLibres
open Salidas (iterar sumar)
open Reinicios (peso)
open CodexBAvocetasUltimos (rama)
open CodexBAvocetasDosParejas
open CodexBAvocetasAntesDeLaVuelta (antes)
open CodexBAvocetasLaParejaQueFalla (mala)
open CodexBAvocetasOchoRestos (alterna)
open CodexBAvocetasCopias (puntas)
attribute [local irreducible] Salidas.T Salidas.iterar Reinicios.peso

variable {x d k : ℕ}

theorem rechaza (a : 0<x) (l : iterar d x=1)
    (r : (peso d x+k)%2=1) (u : 3<3^(peso d x+k)) : ¬Reunion x d k := by
  obtain ⟨g,e,f⟩ := mala (by rw [alterna,r]) u
  have t (p : ℕ) : iterar d (rama x d (p*3^k))=1+p*3^(peso d x+k) := by rw [salida,l]
  rw [Reunion,puntas,sumar,sumar,t,t]
  rintro (⟨j,b,v⟩|⟨j,b,v⟩)
  · rcases lt_or_ge j d with h|h
    · have w := antes a h l (2*3^k)
      rw [v,show 4*3^peso d x*(2*3^k)=8*3^(peso d x+k) by rw [pow_add];ring] at w
      omega
    obtain ⟨i,rfl⟩ := Nat.exists_eq_add_of_le h
    rw [sumar,t] at v
    exact g ⟨i,by omega,4,le_rfl,v⟩
  rcases lt_or_ge j d with h|h
  · have w := antes a h l (3*3^k)
    rw [v,show 4*3^peso d x*(3*3^k)=12*3^(peso d x+k) by rw [pow_add];ring] at w
    omega
  obtain ⟨i,rfl⟩ := Nat.exists_eq_add_of_le h
  rw [sumar,t] at v
  exact g ⟨4,le_rfl,i,by omega,v.symm⟩

theorem exacta (a : 0<x) (l : iterar d x=1) (v : 2≤peso d x+k) :
    Reunion x d k ↔ Senal x d k := by
  refine ⟨fun g=>?_,reunion⟩
  rw [detector a]
  refine ⟨l,?_⟩
  by_contra! f
  have u : (3:ℕ)<3^(peso d x+k) :=
    (show (3:ℕ)<3^2 by decide).trans_le (Nat.pow_le_pow_right (by decide) v)
  exact rechaza a l (by omega) u g

theorem elige (a : 0<x) (l : iterar d x=1) (v : 2≤peso d x) (k : ℕ) :
    Reunion x d k ↔ (peso d x+k)%2=0 := by
  rw [exacta a l (by omega),detector a,and_iff_right l]

theorem complementarias (a : 0<x) (l : iterar d x=1) (v : 2≤peso d x) :
    Reunion x d 0 ↔ ¬Reunion x d 1 := by
  rw [elige a l v,elige a l v]
  omega

end CodexBAvocetasRelojesLibres
#print axioms CodexBAvocetasRelojesLibres.rechaza
#print axioms CodexBAvocetasRelojesLibres.exacta
#print axioms CodexBAvocetasRelojesLibres.elige
#print axioms CodexBAvocetasRelojesLibres.complementarias
