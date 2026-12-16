import MinimoConos
namespace IndiceOnce.Conos
set_option maxHeartbeats 3000000

theorem nueveDecimos : Pesos 9 10 16777216 4817990 12950156 24165847 :=
  ⟨by decide,by decide,by decide,by decide +kernel,by decide +kernel,by decide +kernel⟩

theorem novecientosSiete : Pesos 907 1000 16777216 4771462 12924104 24234533 :=
  ⟨by decide,by decide,by decide,by decide +kernel,by decide +kernel,by decide +kernel⟩

theorem noventaUno : Pesos 91 100 16777216 4751659 12912955 24264030 :=
  ⟨by decide,by decide,by decide,by decide +kernel,by decide +kernel,by decide +kernel⟩

#print axioms nueveDecimos
#print axioms novecientosSiete
#print axioms noventaUno
end IndiceOnce.Conos
