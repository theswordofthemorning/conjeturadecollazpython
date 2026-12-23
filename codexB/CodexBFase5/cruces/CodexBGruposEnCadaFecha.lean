import CodexBImagenEnUnaFecha

/- Codex B · Para pedir todos los destinos a una fecha determinada
   basta saber el peso del prefijo, incluso para módulos con q. -/
namespace CodexBGruposEnCadaFecha
open Salidas (iterar)
open Reinicios (peso)
open CodexBImagenExacta (imagen destinos)
open CodexBSemillaDeProgresion (B C)
open CodexBPesoNecesario (tres)
open CodexBPesoDeCadaResiduo (minimo)
open CodexBPalabrasPositivas (Palabra)
open CodexBImagenEnUnaFecha (imagen_iff)
attribute [local irreducible] Salidas.T iterar peso
variable {K d h q b L z a M D : ℕ}
set_option maxHeartbeats 1800000

def Cubre (L r m : ℕ) := ∀ z, z%3≠0 → ∃ A, Palabra L r A ∧ A ≡ z [MOD m]

theorem necesita (a₁ : b<B d h q) (e : imagen b (B d h q) (d+L) K=destinos)
    (l : 0<q) (o : Nat.Coprime 2 q) (p : 0<K) : Cubre L (K-peso d b) (C K h q) := by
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
  obtain ⟨A,f,r⟩ := (imagen_iff a₁ k.le t L).mp (by rw [e];exact t)
  exact ⟨A,f,Nat.ModEq.add_left_cancel' a (r.trans g)⟩

theorem suficiente (l : 0<q) (f : b<B d h q) (p : peso d b<K)
    (e : Cubre L (K-peso d b) (C K h q)) :
    imagen b (B d h q) (d+L) K=destinos := by
  ext z
  constructor
  · rintro ⟨x,c,_,w,rfl⟩
    exact CodexBTodosLosResiduos.necesario c (by rw [w];omega)
  intro u
  let a := 3^(K-peso d b)*iterar d b
  obtain ⟨y,_,g⟩ := CodexBDosOrdenesUnPeso.fija (by unfold C;positivity : 0<C K h q)
    (by simp : Nat.Coprime 1 (C K h q)) a (2^L*z)
  rw [one_mul,add_comm] at g
  have v : y%3≠0 := by
    have w := g.of_dvd (tres (by omega : 0<K) h q)
    have m : 3∣a := dvd_mul_of_dvd_left (dvd_pow_self _ (by omega : K-peso d b≠0)) _
    obtain ⟨r,c⟩ := m
    rw [c,Nat.ModEq,Nat.mul_add_mod] at w
    exact fun x=>CodexBPasoTernario.unidad z u L (w.symm.trans x)
  obtain ⟨A,t,r⟩ := e y v
  exact (imagen_iff f p.le u L).mpr ⟨A,t,(r.add_left _).trans g⟩

theorem criterio (l : 0<q) (o : Nat.Coprime 2 q) (p : 0<K) (f : b<B d h q) :
    imagen b (B d h q) (d+L) K=destinos ↔
      peso d b<K ∧ Cubre L (K-peso d b) (C K h q) :=
  ⟨fun e=>⟨minimo e p,necesita f e l o p⟩,fun ⟨v,t⟩=>suficiente l f v t⟩

theorem agrupa (l : 0<q) (o : Nat.Coprime 2 q) (p : 0<K)
    (f : b<B d h q) (g : a<B D h q) (e : peso d b=peso D a) :
    imagen b (B d h q) (d+L) K=destinos ↔ imagen a (B D h q) (D+L) K=destinos := by
  rw [criterio l o p f,criterio l o p g,e]

end CodexBGruposEnCadaFecha
#print axioms CodexBGruposEnCadaFecha.necesita
#print axioms CodexBGruposEnCadaFecha.suficiente
#print axioms CodexBGruposEnCadaFecha.criterio
#print axioms CodexBGruposEnCadaFecha.agrupa
