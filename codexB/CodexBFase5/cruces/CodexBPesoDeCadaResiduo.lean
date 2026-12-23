import CodexBCincoAusencias
import CodexBFechaAlPesoMinimo

/- Codex B · El criterio para una sola clase es el criterio común
   de un módulo con tantos bits como impares del prefijo real. -/
namespace CodexBPesoDeCadaResiduo
open Salidas (iterar)
open Reinicios (peso)
open CodexBImagenExacta (imagen destinos)
open CodexBSemillaDeProgresion (B C inicio cota)
open CodexBPesoNecesario (Estable tres)
open CodexBSumasDeImpares (Forma Cubre)
open CodexBDestinosDeUnResiduo (tiempo obliga hay)
attribute [local irreducible] Salidas.T iterar peso
variable {K d h q b L z : ℕ}
set_option maxHeartbeats 1800000

def estableEn (b M K : ℕ) := ∃ n, ∀ N≥n, imagen b M N K=destinos

theorem fuerza (e : imagen b (B d h q) (d+L) K=destinos) (u : z%3≠0) :
    peso d b≤K ∧ hay d h q b K L z :=
  obliga (by rw [e];exact u)

theorem minimo (e : imagen b (B d h q) (d+L) K=destinos) (p : 0<K) :
    peso d b<K := by
  obtain ⟨m,A,t,f⟩ := fuerza e (by decide : 1%3≠0)
  obtain ⟨_,B,v,g⟩ := fuerza e (by decide : 2%3≠0)
  by_contra! r
  have b : K-peso d b=0 := by omega
  rw [b] at t v
  have c : A=B := by cases t;cases v;rfl
  rw [c] at f
  have a : 1 ≡ 2 [MOD 3] := Nat.ModEq.cancel_left_of_coprime
    (((by decide : Nat.Coprime 3 2).pow_right L)) ((f.symm.trans g).of_dvd (tres p _ _))
  exact absurd a (by decide)

theorem necesita (e : imagen b (B d h q) (d+L) K=destinos)
    (l : 0<q) (o : Nat.Coprime 2 q) (p : 0<K) : Cubre (K-peso d b) (C K h q) := by
  have k := minimo e p
  intro z u
  let a := 3^(K-peso d b)*iterar d b
  have m : Nat.Coprime 2 (C K h q) :=
    ((by decide : Nat.Coprime 2 3).pow_right _).mul_right o
  obtain ⟨x,_,g⟩ := CodexBDosOrdenesUnPeso.fija (by unfold C;positivity)
    (m.pow_left L) 0 (a+z)
  rw [add_zero] at g
  have t : x%3≠0 := by
    have w := g.of_dvd (tres p h q)
    have v : 3∣a := dvd_mul_of_dvd_left (dvd_pow_self _ (by omega : K-peso d b≠0)) _
    obtain ⟨r,c⟩ := v
    rw [c,Nat.ModEq,Nat.mul_add_mod] at w
    intro b
    rw [Nat.mul_mod,b,mul_zero,Nat.zero_mod] at w
    exact u w.symm
  obtain ⟨_,A,f,r⟩ := fuerza e t
  exact ⟨A,f,Nat.ModEq.add_left_cancel' a (r.trans g)⟩

theorem criterio (l : 0<q) (o : Nat.Coprime 2 q) (p : 0<K) (a : b<B d h q) :
    estableEn b (B d h q) K ↔ Estable (B (peso d b) h q) K := by
  rw [CodexBSuficienciaDeLasSumas.criterio l o p]
  constructor
  · rintro ⟨n,u⟩
    have e := u (d+n) (Nat.le_add_left _ _)
    exact ⟨minimo e p,necesita e l o p⟩
  rintro ⟨v,t⟩
  obtain ⟨m,i⟩ := CodexBDestinosDeUnResiduo.tarde K h q
  refine ⟨d+m,?_⟩
  intro N n
  rw [show N=d+(N-d) by omega]
  ext z
  constructor
  · rintro ⟨x,c,_,w,rfl⟩
    exact CodexBTodosLosResiduos.necesario c (by rw [w];exact p)
  intro u
  have tm := i (N-d) (by omega)
  have e := CodexBSuficienciaDeLasSumas.resta
    (show peso d b+(K-peso d b)=K by omega) (cota (inicio a))
    (show z%3≠0 from u)
    ((Nat.le_add_right _ _).trans tm.2) (by omega)
  obtain ⟨A,g,f⟩ := t _ e.2.1
  apply CodexBDestinosDeUnResiduo.basta l o a v.le tm u
  refine ⟨A,g,?_⟩
  have y := f.add_left (3^(K-peso d b)*iterar d b)
  rwa [Nat.add_sub_of_le e.2.2] at y

theorem puro (p : 0<K) (a : b<B d h 1) :
    estableEn b (B d h 1) K ↔ peso d b<K := by
  rw [criterio (by decide) (by decide) p a]
  simpa [B] using CodexBSuficienciaDeLasSumas.binario_ternario (peso d b) h p

theorem por73 (p : 0<K) (a : b<B d h 73) :
    estableEn b (B d h 73) K ↔ peso d b+4≤K := by
  rw [criterio (by decide) (by decide) p a,CodexBRelojDeSetentaYTres.umbral _ _ p]

end CodexBPesoDeCadaResiduo
#print axioms CodexBPesoDeCadaResiduo.fuerza
#print axioms CodexBPesoDeCadaResiduo.minimo
#print axioms CodexBPesoDeCadaResiduo.necesita
#print axioms CodexBPesoDeCadaResiduo.criterio
#print axioms CodexBPesoDeCadaResiduo.puro
#print axioms CodexBPesoDeCadaResiduo.por73
