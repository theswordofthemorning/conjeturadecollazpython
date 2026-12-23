import CodexBSaldoCorto

/- Codex B · Datos suficientes para sustituir una pareja por su
   enlace. El cociente de pendientes excede uno y el término
   independiente también es positivo en coordenadas de viajero. -/
namespace CodexBFichaCorta
open Salidas Reinicios CodexBArranque CodexBNudoDeV CodexBUltimoBrazo
open CodexBBalanzaV CodexBDosPasosCortos CodexBDosExcepciones
open CodexBAjusteEnlace CodexBPasoVeintiocho CodexBCincoPuertas
attribute [local irreducible] T iterar peso QuinceMenos.pendientes
variable {r s d k x y q : ℕ}

theorem estricto (b : 0<d) (g : x%2=1) (v : iterar d x=V y)
    (a : peso d x=k+1) (p : 2^d<3^k) : 3^k*x<2^d*y := by
  obtain ⟨i,rfl⟩ := Nat.exists_eq_succ_of_ne_zero b.ne'
  have f := BasesPadres.cota i (T x)
  rw [iterar] at v
  rw [peso,g,add_comm 1] at a
  rw [Nat.add_right_cancel a,v] at f
  have e := Nat.mul_le_mul_left 2 f
  rw [mul_left_comm,show 2*T x=3*x+1 by rw [T,ite_eq_right (by omega)];omega,
    ←mul_assoc,←pow_succ',V,mul_add,mul_add,mul_one,mul_one,
    mul_left_comm (3^k),mul_left_comm (2^(i+1))] at e
  change 3^k*x<2^(i+1)*y
  change 2^(i+1)<3^k at p
  omega

structure Ficha where
  bits : ℕ
  tritos : ℕ
  relacion : ℕ → ℕ → Prop

structure Correcta (r s : ℕ) (f : Ficha) : Prop where
  enlace : Enlace r s f.bits f.tritos f.relacion
  binario : 0<f.bits
  sube : 2^f.bits<3^f.tritos
  padres : ∀ {x y}, f.relacion x y → En r x ∧ En s y
  corto : ∀ {x y}, f.relacion x y → Corto (f.bits+f.tritos) x y
  termino : ∀ {x y}, f.relacion x y → 3^f.tritos*x<2^f.bits*y
  saldo : ∀ {x y z w}, f.relacion x y → f.relacion z w → Balance f.bits f.tritos x y z w

def regular (r s q : ℕ) : Ficha :=
  ⟨28,CodexBNudoCorto.h r,CodexBNudoCorto.Por r s q⟩

def rapida (r s d k : ℕ) : Ficha := ⟨d,k,Cita r s d⟩

theorem regular_ok (p : Padre r) (e : Padre s) (a : validaPuerta q (V s%27)) :
    Correcta r s (regular r s q) := by
  have t : 2^28<3^(CodexBNudoCorto.h r) :=
    lt_of_lt_of_le (by decide : 2^28<3^18)
      (Nat.pow_le_pow_right (by decide) (by
        have := (ancho (dentro p 0)).1
        rw [CodexBNudoCorto.h];omega))
  refine ⟨CodexBNudoCorto.sale_por p e a,by exact (by decide : 0<28),t,fun b=>⟨b.1,b.2.1⟩,fun b=>corto_por a b,
    ?_,fun u v=>CodexBSaldoCorto.nudo a u v⟩
  intro x y u
  exact estricto (d:=28) (k:=CodexBNudoCorto.h r) (by decide) (by have := cuatro u.1;omega) u.2.2.2 (pasos a u).1 t

theorem rapida_ok (p : Padre r) (e : Padre s) (m : s%9=1) (b : Breve r d k) :
    Correcta r s (rapida r s d k) := by
  have f : Enlace r s d k (Cita r s d) := by
    rcases b with ⟨u,rfl,rfl⟩|⟨u,rfl,rfl⟩
    · exact pareja p e (primera p e m u)
    exact pareja p e (segunda p e m u)
  have a : 2^d<3^k := by rcases b with ⟨_,rfl,rfl⟩|⟨_,rfl,rfl⟩ <;> decide
  refine ⟨f,show 0<d by rw [Breve] at b;omega,a,fun u=>⟨u.1,u.2.1⟩,fun u=>CodexBDosPasosCortos.corto b u,
    ?_,fun u v=>CodexBSaldoCorto.breve b u v⟩
  intro x y v
  exact estricto (d:=d) (k:=k) (by rw [Breve] at b;omega) (by have := cuatro v.1;omega) v.2.2
    (reloj b v.1) a

structure Regla where
  elige : ℕ → ℕ → Ficha
  correcta : ∀ {r s}, Padre r → Padre s → Correcta r s (elige r s)

def fija : Regla :=
  ⟨fun r s=>regular r s (puerta s),fun p e=>regular_ok p e (cinco e)⟩

def corta (r s : ℕ) : Ficha :=
  if s%9=1 ∧ r%65536=47871 then rapida r s 14 9
  else if s%9=1 ∧ r%65536=53759 then rapida r s 15 10
  else regular r s (puerta s)

theorem corta_ok (p : Padre r) (e : Padre s) : Correcta r s (corta r s) := by
  rw [corta]
  split
  · rename_i m
    exact rapida_ok p e m.1 (.inl ⟨m.2,rfl,rfl⟩)
  split
  · rename_i m
    exact rapida_ok p e m.1 (.inr ⟨m.2,rfl,rfl⟩)
  exact regular_ok p e (cinco e)

def variable28 : Regla := ⟨corta,fun p e=>corta_ok p e⟩

end CodexBFichaCorta
#print axioms CodexBFichaCorta.estricto
#print axioms CodexBFichaCorta.regular_ok
#print axioms CodexBFichaCorta.rapida_ok
#print axioms CodexBFichaCorta.fija
#print axioms CodexBFichaCorta.variable28
