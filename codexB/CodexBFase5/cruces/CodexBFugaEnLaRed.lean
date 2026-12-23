import CodexBRelojDeMarcas
import CodexBOchentaYUnEnlaces

/- Codex B · Ninguna fuga se transforma en ciclo, ni al revés.
   Los retornos de la red cuentan tiempo real y excluyen ciclos breves. -/
namespace CodexBFugaEnLaRed
open Salidas (iterar sumar)
open CodexBEncuentroDieciseis (viajero grande)
open CodexBUnaSalida (sigue enlaza)
open CodexBRedFuncional (mantiene recorre)
open CodexBEntradaDeTodos (proyecta destino)
open CodexBSeccionDeLaRed
open CodexBRelojDeMarcas
open CodexBEntrada (Periodico Repite clase)
open IgualdadIdentitaria (Identicos identicos_trans)
attribute [local irreducible] Salidas.T iterar Reinicios.peso QuinceMenos.pendientes
variable {x w m n : ℕ}
set_option maxHeartbeats 1200000

def RepiteF (w : ℕ) := ∃ m n, 0<n ∧ sigue^[n] (sigue^[m] w)=sigue^[m] w

theorem final_en_clase (_p : viajero w) : Identicos w (ultimo w) :=
  (CodexBIdentidad.shortcut _ _).mpr ⟨CodexBUnaSalida.corte w-1,0,by rw [iterar];rfl⟩

theorem fiel (p : 0<x) : Repite x ↔ RepiteF (proyecta x) := by
  constructor
  · rintro ⟨d,h⟩
    obtain ⟨j,w,a,e⟩ := cubre_todos (BasesPadres.positivo d x p)
    have f := CodexBEntrada.despues h j
    rw [←e] at f
    obtain ⟨m,_,b⟩ := recorre p (d+j)
    rw [sumar,←e,recupera a] at b
    exact ⟨m,by rw [b];exact (ciclo a).mp f⟩
  rintro ⟨m,n,a,g⟩
  obtain ⟨q,e⟩ := destino p
  obtain ⟨u,v⟩ := mantiene q m
  have h := (ciclo u).mpr ⟨n,a,g⟩
  apply (clase (identicos_trans e (identicos_trans v (final_en_clase u)))).mpr
  exact ⟨0,by rw [iterar];exact h⟩

theorem fuga (p : 0<x) :
    Function.Injective (fun j=>iterar j x) ↔
    Function.Injective (fun m=>sigue^[m] (proyecta x)) := by
  rw [←CodexBEntrada.fuga,fiel p]
  constructor
  · intro h i j e
    have a {u v : ℕ} (l : u<v) (r : sigue^[u] (proyecta x)=sigue^[v] (proyecta x)) : False := by
      apply h
      refine ⟨u,v-u,by omega,?_⟩
      rw [←Function.iterate_add_apply,Nat.sub_add_cancel l.le,r]
    rcases lt_trichotomy i j with l|l|l
    · exact False.elim (a l e)
    · exact l
    exact False.elim (a l e.symm)
  rintro h ⟨m,n,l,e⟩
  rw [←Function.iterate_add_apply] at e
  have := h e
  omega

theorem vuelve (e : sigue^[n] w=w) (m : ℕ) : sigue^[n*m] w=w := by
  induction m with
  | zero => rw [mul_zero];rfl
  | succ m ih => rw [Nat.mul_succ,Function.iterate_add_apply,e,ih]

theorem unico (p : viajero w) (a : 0<n) (e : sigue^[n] w=w)
    (f : Identicos w 1) : w=159 := by
  have := grande p
  obtain ⟨j,t⟩ := (CodexBSumidero159.llegada (by omega : 0<w)).mp f
  rw [CodexBEntradaDeTodos.propio p] at t
  obtain ⟨k,u⟩ := Nat.exists_eq_add_of_le (Nat.le_mul_of_pos_left j a)
  have v := vuelve e j
  rw [u,add_comm,Function.iterate_add_apply,t,CodexBSumidero159.fijo] at v
  exact v.symm

theorem breve (p : viajero w) (a : 0<n) (b : n≤81) (e : sigue^[n] w=w) : w=159 := by
  obtain ⟨q,m⟩ := cotas p n
  have r := (vuelta p).mpr ⟨n,rfl,e⟩
  have h : 0<ultimo w := BasesPadres.positivo _ w (by have := grande p;omega)
  have f := CodexBOchentaYUnEnlaces.breve h (by omega : 0<reloj w n) (by omega) r
  exact unico p a e (identicos_trans (final_en_clase p) f)

theorem fijo (p : viajero w) : sigue w=w ↔ w=159 := by
  constructor
  · intro g
    exact breve p (by decide : 0<1) (by decide) g
  rintro rfl
  exact CodexBSumidero159.fechas.2.2

end CodexBFugaEnLaRed
#print axioms CodexBFugaEnLaRed.fiel
#print axioms CodexBFugaEnLaRed.fuga
#print axioms CodexBFugaEnLaRed.unico
#print axioms CodexBFugaEnLaRed.breve
#print axioms CodexBFugaEnLaRed.fijo
