import CodexBSaldoDeLosPrefijos
import CodexBCuarentaYSeisEnTresLetras

/- Codex B · R241. Toda órbita que evita el 1 y se lee desde
   un mínimo sigue una rama de la búsqueda mientras no dé
   una pareja en la misma clave con saldo creciente. -/
namespace CodexBTestigoDeUnaSubida
open CodexBCincoLetras (Letra lee numero)
open CodexBOchoFilas (U)
open CodexBPalabrasDeCincoLetras (Dibujo mantiene)
open CodexBLectorDeTresPosiciones (Registro clave busca prueba alguna_de acepta queda)
open CodexBSaldoDeLosPrefijos (Desde saldo letra marca paso cero mayor)
open CodexBVueltaRealEnCadaNivel (Expande sube)
open CodexBMismoDibujoMasArriba (Sube)
attribute [local irreducible] Salidas.T Salidas.iterar Reinicios.peso QuinceMenos.pendientes
variable {x b i j n N : ℕ} {L : Registro}
set_option maxHeartbeats 1550000

def Evita (x b N : ℕ) := ∀ i j, i<j → j≤N → marca x b i=marca x b j → saldo x j≤saldo x i
def Pasado (x b i : ℕ) (L : Registro) := ∀ v∈L, ∃ j < i, v=(marca x b j,saldo x j)
def Hallazgo (x b N : ℕ) :=
  ∃ i d, i+d≤N ∧ Sube (U^[i] x) b d ∧ Expande (U^[i] x) d

theorem lector (p : Desde x) (a : Evita x b N) (u : i+n≤N+1) (h : Pasado x b i L) :
    busca b n (letra x i) (letra x (i+1)) (saldo x i) L=true := by
  induction n generalizing i L with
  | zero => rfl
  | succ n ih =>
    rw [busca,paso p i]
    apply alguna_de (letra x (i+2))
    rw [Bool.and_eq_true,Bool.and_eq_true]
    refine ⟨⟨?_,acepta ?_⟩,ih (i:= i+1) (by omega) ?_⟩
    · rw [paso p (i+1)]
      exact queda (paso p (i+2))
    · intro v l e
      obtain ⟨j,t,rfl⟩ := h v l
      exact a j i t (by omega) e.symm
    · intro v l
      rcases List.mem_cons.mp l with r|r
      · exact ⟨i,by omega,r⟩
      obtain ⟨j,k,g⟩ := h v r
      exact ⟨j,by omega,g⟩

theorem detecta (p : Desde x) (a : Evita x b N) : prueba b (N+1)=true := by
  apply alguna_de (letra x 0)
  apply alguna_de (letra x 1)
  have h := lector (n:=N+1) (i:=0) (L:=[]) p a (by omega) (by simp [Pasado])
  rw [cero] at h
  exact h

theorem igual {a v : Letra} (e : numero a=numero v) : a=v := by
  cases a <;> cases v <;> simp [numero] at *

theorem lee_marca (k : b≤2) (e : marca x b i=marca x b j) :
    Dibujo (U^[i] x) (U^[j] x) b := by
  have h (n : ℕ) : numero (letra x n)<5 := (CodexBCincoPorCuatro.limites _).1
  have z := h i
  have t := h j
  have q := h (i+1)
  have u := h (j+1)
  have v := h (i+2)
  have w := h (j+2)
  intro n l
  rw [←Function.iterate_add_apply,←Function.iterate_add_apply,
      add_comm n i,add_comm n j]
  change letra x (i+n)=letra x (j+n)
  apply igual
  unfold marca clave at e
  rcases (show n=0 ∨ n=1 ∨ n=2 by omega) with rfl|rfl|rfl
  · rw [add_zero,add_zero];split_ifs at e <;> omega
  · split_ifs at e <;> omega
  · split_ifs at e <;> omega

theorem encuentra (p : Desde x) (k : b≤2) (l : N<1636) (g : prueba b (N+1)=false) :
    Hallazgo x b N := by
  have r : ¬Evita x b N := fun a=>Bool.noConfusion (g.symm.trans (detecta p a))
  unfold Evita at r
  push Not at r
  obtain ⟨i,j,z,t,h,u⟩ := r
  obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le z.le
  have v := mayor p (by omega : 0<d) (by omega) u
  have a := lee_marca k h
  rw [add_comm i d,Function.iterate_add_apply] at a
  exact ⟨i,d,t,⟨by omega,a,sube (mantiene p.sitio i) v⟩,v⟩

theorem dos (p : Desde x) : Hallazgo x 0 2 :=
  encuentra p (by decide) (by decide) CodexBLectorDeTresPosiciones.descarta_una

theorem cuatro (p : Desde x) : Hallazgo x 1 4 :=
  encuentra p (by decide) (by decide) CodexBLectorDeTresPosiciones.descarta_dos

theorem cuarenta_y_seis (p : Desde x) : Hallazgo x 2 46 :=
  encuentra p (by decide) (by decide) CodexBCuarentaYSeisEnTresLetras.descarta

end CodexBTestigoDeUnaSubida
#print axioms CodexBTestigoDeUnaSubida.lector
#print axioms CodexBTestigoDeUnaSubida.detecta
#print axioms CodexBTestigoDeUnaSubida.lee_marca
#print axioms CodexBTestigoDeUnaSubida.encuentra
#print axioms CodexBTestigoDeUnaSubida.dos
#print axioms CodexBTestigoDeUnaSubida.cuatro
#print axioms CodexBTestigoDeUnaSubida.cuarenta_y_seis

