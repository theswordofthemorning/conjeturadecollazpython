import CodexBOrdenPorSuelo
import CodexBCartasEnCadaClase

/- Codex B · Una inversión de las velocidades entre dos nombres
   es la única forma de distinguir una carta de sus copias altas. -/
namespace CodexBCambioDeOrden
open Salidas (iterar)
open Reinicios (peso)
open CodexBTrasladaCita (mueve)
open CodexBOrdenDelMapa (paso)
open CodexBCartaEntera (carta Lee representa compara par retira)
open CodexBOrdenPorSuelo (Respeta conserva)
attribute [local irreducible] Salidas.T iterar peso
variable {D M x y z n : ℕ}

theorem traslada (g : Respeta D x) (M n : ℕ) :
    carta D M (x+6^D*(M*n))=carta D M x := by
  funext a b
  apply propext
  constructor
  · rintro ⟨Y,Z,p,q,h⟩
    obtain ⟨y,f,rfl⟩ := retira p
    obtain ⟨z,e,rfl⟩ := retira q
    exact ⟨y,z,f,e,(conserva g f.izq f.der f.cita e.izq e.der e.cita _).mp h⟩
  rintro ⟨y,z,p,q,h⟩
  exact ⟨_,_,(par p.izq p.der n).mpr p,(par q.izq q.der n).mpr q,
    (conserva g p.izq p.der p.cita q.izq q.der q.cita _).mpr h⟩

theorem invierte (u : 0<M) (f : ¬Respeta D x) :
    ∃ L, ∀ n>L, carta D M (x+6^D*(M*n))≠carta D M x := by
  unfold Respeta at f
  push Not at f
  obtain ⟨i,j,y,k,l,z,h,t,e,a,b,g,w,s⟩ := f
  obtain ⟨A,p,r,v⟩ := representa h t e M
  obtain ⟨B,q,F,G⟩ := representa a b g M
  refine ⟨z,fun n lz ep=>?_⟩
  have Y := (par p.izq p.der n).mpr p
  have Z := (par q.izq q.der n).mpr q
  have c := (compara Y Z).mp (ep.symm ▸ (compara p q).mpr w)
  rw [r,v,F,G] at c
  change y+paso D x i j y*(M*n) ≤ z+paso D x k l z*(M*n) at c
  have d := Nat.mul_le_mul_right (M*n) s
  rw [Nat.succ_mul] at d
  have := Nat.le_mul_of_pos_left n u
  omega

theorem exacta (u : 0<M) :
    Respeta D x ↔ ∀ n, carta D M (x+6^D*(M*n))=carta D M x := by
  refine ⟨fun f=>traslada f M,fun e=>?_⟩
  by_contra h
  obtain ⟨n,g⟩ := invierte u h
  exact g (n+1) (by omega) (e _)

end CodexBCambioDeOrden
#print axioms CodexBCambioDeOrden.traslada
#print axioms CodexBCambioDeOrden.invierte
#print axioms CodexBCambioDeOrden.exacta
