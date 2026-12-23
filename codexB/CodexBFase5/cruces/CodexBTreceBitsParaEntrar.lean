import CodexBOchoPasosAlValle

/- Codex B · R217. Trece bits de elección en cualquier
   progresión de paso 2^J 3^H. Los índices libres se transportan
   a una progresión de valles cuya parte binaria es ocho. -/
namespace CodexBTreceBitsParaEntrar
open Salidas (iterar T sumar)
open Reinicios (peso alzar)
open CodexBAntesDeDosImpares (valor)
open CodexBDocePuentes (Puente sitio)
open CodexBCuatroClasesQueImitan (Cuatro)
open CodexBOchoPasosAlValle
attribute [local irreducible] T iterar peso QuinceMenos.pendientes
variable {x y s J H b n i : ℕ}
set_option maxHeartbeats 1750000

def sub (x J H t : ℕ) := x+2^J*3^H*t
def carga (x J H : ℕ) := peso J x+H
def tramo (x J H u t : ℕ) := sub x J H (u+8192*t)
def valle (s m t : ℕ) := s+72*3^(m+4)*t

theorem eleva (x J H t : ℕ) :
    iterar J (sub x J H t) = iterar J x+3^carga x J H*t ∧
    peso J (sub x J H t)=peso J x := by
  rw [sub,mul_assoc,(alzar ..).1,(alzar ..).2,carga,pow_add,mul_assoc]
  exact ⟨rfl,rfl⟩

theorem ajusta (x J H b : ℕ) :
    ∃ u<8192, ∃ h, h%8=(b+1)%8 ∧ ∀ t, iterar J (tramo x J H u t)=
      inicio (h+8*3^carga x J H*t) := by
  obtain ⟨u,l,g⟩ := CodexBDosOrdenesUnPeso.fija (by decide : 0<8192)
    ((show Nat.Coprime 3 8192 by decide).pow_left (carga x J H))
      (iterar J x) (inicio ((b+1)%8))
  unfold Nat.ModEq at g
  rw [Nat.mod_eq_of_lt (control b),add_comm] at g
  obtain ⟨h,k,p⟩ := descompone g
  refine ⟨u,l,h,p,fun t=>?_⟩
  rw [tramo,(eleva ..).1,mul_add,←add_assoc,k]
  unfold inicio
  ring

theorem traslada (s m t : ℕ) :
    destino (s+8*3^m*t)=valle (destino s) m t := by
  unfold destino valle
  rw [pow_add]
  ring

theorem cuatro (g : Cuatro b) (x J H : ℕ) :
    ∃ u<8192, ∃ s, Cuatro s ∧ s≡b [MOD 72] ∧
    ∀ t, let w := tramo x J H u t
         let r := valle s (carga x J H) t
         Cuatro r ∧ Puente (sitio (iterar J w)) r ∧
           iterar (J+8) w=valor r ∧ peso (J+8) w=peso J x+6 := by
  obtain ⟨u,l,h,f,t⟩ := ajusta x J H b
  obtain ⟨c,k⟩ := letra g f
  refine ⟨u,l,_,k,c,fun i=>?_⟩
  have q := (letra (h:=h+8*3^carga x J H*i) g (by rw [mul_assoc];omega)).2
  have r := puente q.1.1
  have a := ocho (h+8*3^carga x J H*i)
  dsimp only
  have y : peso J (tramo x J H u i)=peso J x := (eleva ..).2
  rw [sumar,Cota.sumaPeso,t,y,←traslada]
  exact ⟨q,r,a.1,by rw [a.2]⟩

end CodexBTreceBitsParaEntrar
#print axioms CodexBTreceBitsParaEntrar.eleva
#print axioms CodexBTreceBitsParaEntrar.ajusta
#print axioms CodexBTreceBitsParaEntrar.traslada
#print axioms CodexBTreceBitsParaEntrar.cuatro
