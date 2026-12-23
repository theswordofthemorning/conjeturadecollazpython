import CodexBCotaDelReloj
import CodexBTrasladaCita
import CodexBPeriodicas

/- Codex B · Una tabla por residuos de seis elevado a K que anticipa
   a la vez los dos relojes. La periodicidad es exacta para el precio
   truncado en todo origen positivo. Para el reloj físico se requiere
   estar después de la primera vuelta. -/
namespace CodexBModeloDelReloj
open Salidas (iterar sumar)
open CodexBRelojSinCota CodexBSeisElevado
open CodexBPeriodicas
attribute [local irreducible] Salidas.T iterar Reinicios.peso
variable {x y j K n : ℕ}

def modelo (K x j : ℕ) := Precio (x%6^K+6^K) (min j K) K

theorem local_fisica : Fisica x j K ↔ breve K x j := by
  constructor
  · rintro ⟨y,d,p,q,f,g⟩
    exact ⟨y,p,q,d,f,g⟩
  rintro ⟨y,p,q,d,f,g⟩
  exact ⟨y,d,p,q,f,g⟩

theorem cerca (a : 0<x) (l : j≤K) (n : ℕ) :
    Precio x j K ↔ Precio (x+6^K*n) j K := by
  rw [exacta a l (show 0<n+1 by omega),
      exacta (show 0<x+6^K*n by omega) l (show 0<1 by decide)]
  rw [Nat.mul_succ,mul_one,add_assoc]

theorem fija (a : 0<x) (l : j≤K) :
    modelo K x j ↔ Precio x j K := by
  have h : 0<x%6^K+6^K := by positivity
  rw [modelo,min_eq_left l,cerca h l (x/6^K),cerca a l 1]
  rw [mul_one,add_right_comm (x%6^K),Nat.mod_add_div]

theorem misma (w : x ≡ y [MOD 6^K]) : modelo K x=modelo K y := by
  funext j
  unfold modelo
  rw [show x%6^K=y%6^K from w]

theorem alza (a : 0<x) (p : 0<n) (K : ℕ) : corta K (x+6^K*n)=modelo K x := by
  funext j
  have h : modelo K x j=modelo K x (min j K) := by
    simp only [modelo,min_assoc,min_self]
  rw [corta,h]
  apply propext
  rw [fija a (min_le_right _ _),exacta a (min_le_right _ _) p,local_fisica]

theorem segunda (a : 6^K<x) : corta K x=modelo K x := by
  let y := x-6^K
  have b : x=y+6^K*1 := by unfold y;omega
  have p : y ≡ x [MOD 6^K] := by
    rw [b]
    exact (show y%6^K=(y+6^K*1)%6^K by simp)
  calc
    _ = corta K (y+6^K*1) := by rw [←b]
    _ = modelo K y := alza (Nat.sub_pos_of_lt a) (by decide) K
    _ = _ := misma p

theorem tope (j K x : ℕ) : modelo K x j=modelo K x (min j K) := by
  simp only [modelo,min_assoc,min_self]

theorem precio (a : 0<x) (h : modelo K x j) : CodexBPrecioTecho.Pierde x j := by
  rw [tope] at h
  obtain ⟨y,d,g,_,e,f⟩ := (fija a (min_le_right _ _)).mp h
  exact CodexBPrecioTecho.prolonga ⟨y,d,g,e,f⟩ (min_le_left _ _)

end CodexBModeloDelReloj

#print axioms CodexBModeloDelReloj.fija
#print axioms CodexBModeloDelReloj.misma
#print axioms CodexBModeloDelReloj.alza
#print axioms CodexBModeloDelReloj.segunda
#print axioms CodexBModeloDelReloj.precio
