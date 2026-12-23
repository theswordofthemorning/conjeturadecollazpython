import CodexBTodoPadreEsValle

/- Codex B · R220. Las fechas de los puentes se pueden marcar
   sobre T sin calcular los valles. El sello de cima es local,
   de cinco bits y dos tritos. -/
namespace CodexBCalendarioDeCimas
open Salidas (T iterar)
open CodexBAntesDeDosImpares (sigue toma indice par impar propia)
open CodexBVallesYAltos (Alto Sube)
open CodexBInicioDeUnaSubida (Entra)
open CodexBCancelaLaSubida (normal salvo_altos)
open CodexBDocePuentes (Puente sitio)
attribute [local irreducible] T iterar Reinicios.peso QuinceMenos.pendientes
variable {x y z r s n j i : ℕ}
set_option maxHeartbeats 1850000

def Cima (x : ℕ) := x%4=3 ∧ Alto (indice x)
instance (x : ℕ) : Decidable (Cima x) := by unfold Cima;infer_instance

def Cuenta : ℕ → ℕ → ℕ
  | _,0 => 0
  | x,n+1 => Cuenta x n + if Cima (iterar n x) then 1 else 0

def Camino : ℕ → ℕ → ℕ → Prop
  | 0,r,s => r=s
  | n+1,r,s => ∃ t, Camino n r t ∧ Puente t s

theorem local_ (g : x≡y [MOD 288]) : Cima x ↔ Cima y := by
  unfold Nat.ModEq at g
  unfold Cima Alto Entra Sube indice
  omega

theorem instante (p : x%4=3) : toma (T x)=sigue (toma x) := by
  rw [propia p,sigue,T,ite_eq_right (by omega),indice,show (3*x+1)/2=6*((x+1)/4)-1 by omega]

theorem activa (h : Cima x) : Puente (sitio x) (sitio (T x)) := by
  rw [sitio,sitio,instante h.1,propia h.1]
  exact ⟨_,h.2,rfl,rfl⟩

theorem quieta (p : 0<x) (h : ¬Cima x) : sitio (T x)=sitio x := by
  rw [sitio,sitio]
  by_cases a : x=1
  · rw [a,show T 1=2 by decide +kernel,CodexBIdentidadEnCuatroFilas.dos,
      CodexBIdentidadEnCuatroFilas.uno]
  by_cases b : x%2=0
  · rw [T,ite_eq_left b,par (x:=x) (by omega) b]
  by_cases e : x%4=3
  · rw [instante e,propia e]
    exact (salvo_altos (fun f=>h ⟨e,f⟩)).symm
  have q : T x=(3*x+1)/2 := by rw [T,ite_eq_right b]
  rw [impar (x:=x) (by omega) (by omega),par (x:=T x) (by omega) (by omega),
      show T x/2=(3*x+1)/4 by omega]

theorem cuenta (p : 0<x) (n : ℕ) :
    Camino (Cuenta x n) (sitio x) (sitio (iterar n x)) := by
  induction n with
  | zero => rw [Cuenta,Camino,iterar]
  | succ n ih =>
    rw [Cuenta,CodexBVisita.paso]
    split
    next h => exact ⟨_,ih,activa h⟩
    next h =>
      rw [add_zero,quieta (BasesPadres.positivo n x p) h]
      exact ih

theorem fecha (h : x≡y [MOD 288*2^i]) :
    Cima (iterar i x) ↔ Cima (iterar i y) := by
  wlog l : x≤y generalizing x y
  · exact (this h.symm (by omega)).symm
  obtain ⟨j,g⟩ := (Nat.modEq_iff_dvd' l).mp h
  have t : y=x+2^i*(288*j) := by rw [mul_left_comm,←mul_assoc];omega
  rw [t,(Reinicios.alzar ..).1,mul_left_comm (3^_) 288]
  exact local_ (by unfold Nat.ModEq;rw [Nat.add_mul_mod_self_left])

theorem misma (h : x≡y [MOD 288*2^n]) : Cuenta x n=Cuenta y n := by
  induction n with
  | zero => rw [Cuenta,Cuenta]
  | succ n ih =>
    have k := h.of_dvd (Nat.mul_dvd_mul_left 288 (Nat.pow_dvd_pow 2 (Nat.le_succ n)))
    rw [Cuenta,Cuenta,ih k]
    simp only [fecha k]

end CodexBCalendarioDeCimas
#print axioms CodexBCalendarioDeCimas.local_
#print axioms CodexBCalendarioDeCimas.activa
#print axioms CodexBCalendarioDeCimas.quieta
#print axioms CodexBCalendarioDeCimas.cuenta
#print axioms CodexBCalendarioDeCimas.fecha
#print axioms CodexBCalendarioDeCimas.misma
